#include <measurement.h>

#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <numeric>
#include <string>
#include <unordered_map>

namespace
{
    using absi::RealInterval;
    using ampl::Amplitude;
    using ampl::Real;
    using diagram::Diagram;
    using Pattern = std::string_view;

    Real finite_value(Real x)
    {
        if (!std::isfinite(x))
            throw std::overflow_error("Nonfinite measurement arithmetic");
        return x;
    }

    // Expand the norm before squaring it, even for the lower endpoint.
    RealInterval expand(RealInterval mass, Real radius)
    {
        if (radius == 0)
            return mass;
        const auto [lower, upper] = mass;
        const Real lo = std::max(0., std::sqrt(lower) - radius);
        const Real hi = std::sqrt(upper) + radius;
        return {lo * lo, finite_value(hi * hi)};
    }

    const Interval &checked(const Interval &x)
    {
        if (x.min_real() > x.max_real() || x.min_imag() > x.max_imag() || !std::isfinite(x.min_real()) ||
            !std::isfinite(x.max_real()) || !std::isfinite(x.min_imag()) || !std::isfinite(x.max_imag()))
            throw std::invalid_argument("Invalid measurement weight");
        return x;
    }

    void validate(const Diagram &d, Pattern pattern)
    {
        if (pattern.size() != d.height || pattern.find_first_not_of("01?") != Pattern::npos)
            throw std::invalid_argument("Expected one 0, 1 or ? per diagram level");
    }

    bool accepts(char bit, bool side)
    {
        return bit == '?' || bit == (side ? '1' : '0');
    }

    // A fully specified word needs just one Cartesian contraction per node.
    Interval amplitude(const Diagram &d, Pattern pattern,
                       std::unordered_map<const Diagram *, Interval> &cache)
    {
        if (d.height == 0)
            return absi::one;
        auto [it, fresh] = cache.try_emplace(&d);
        Interval &result = it->second;
        if (fresh)
            for (const auto &edge : pattern.front() == '0' ? d.left : d.right)
                result = result + checked(edge.x) * amplitude(*edge.d, pattern.substr(1), cache);
        return result;
    }

    RealInterval word_mass(const Diagram &d, Pattern pattern)
    {
        std::unordered_map<const Diagram *, Interval> cache;
        const auto z = amplitude(d, pattern, cache);
        const auto [lower, upper] = z.squared_modulus();
        return {lower, finite_value(upper)};
    }

    // Split a weight into its midpoint and componentwise uncertainty.
    struct Weight
    {
        Amplitude point;
        Real magnitude;
        Real uncertainty;
    };

    Weight split(const Interval &x)
    {
        checked(x);
        const Real a = std::midpoint(x.min_real(), x.max_real());
        const Real b = std::midpoint(x.min_imag(), x.max_imag());
        const Real u = std::max(a - x.min_real(), x.max_real() - a);
        const Real v = std::max(b - x.min_imag(), x.max_imag() - b);
        return {{a, b}, std::abs(a) + std::abs(b), u + v};
    }

    struct Channel
    {
        Amplitude gram{};
        // Only used on diagonal pairs. L2 bound on the amplitude deviations
        // from the midpoint graph, allowing independent choices per word.
        Real error = 0;

        Real nominal_mass() const
        {
            return std::max(0., finite_value(gram.real()));
        }

        RealInterval mass() const
        {
            const Real center = nominal_mass();
            return expand({center, center}, error);
        }
    };

    // Index 0 rejects the suffix, index 1 accepts. A mismatch routes both
    // child channels to 0 without subtracting nearly equal norms.
    using Channels = std::array<Channel, 2>;
    using Pairs = std::unordered_map<const Diagram *, std::unordered_map<const Diagram *, Channels>>;

    // Raw queries can skip a rejected side entirely, even if its squared
    // norm would overflow. Only normalized queries need the complement.
    template <bool with_complement = false>
    const Channels &contract(const Diagram &a, const Diagram &b, Pattern pattern, Pairs &pairs)
    {
        constexpr int first = with_complement ? 0 : 1;
        auto [it, fresh] = pairs[&a].try_emplace(&b);
        Channels &result = it->second;
        if (!fresh)
            return result;
        if (a.height == 0)
        {
            result[1].gram = ampl::one;
            return result;
        }

        for (bool bit : {false, true})
        {
            const auto &left = bit ? a.right : a.left;
            const auto &right = bit ? b.right : b.left;
            const bool match = accepts(pattern.front(), bit);
            if ((!match && !with_complement) || left.empty() || right.empty())
                continue;
            std::array<Real, 2> error{};
            for (const auto &e : left)
            {
                const auto x = split(e.x);
                for (const auto &f : right)
                {
                    const auto product = std::conj(x.point) * split(f.x).point;
                    const auto &child = contract<with_complement>(*e.d, *f.d, pattern.substr(1), pairs);
                    for (int k = first; k < 2; ++k)
                    {
                        auto &out = result[match && k];
                        out.gram += product * child[k].gram;
                        // Charge each occurrence exactly once, including
                        // parallel edges to the same child.
                        if (&e == &f)
                        {
                            error[k] += (x.magnitude + x.uncertainty) * child[k].error +
                                        x.uncertainty * std::sqrt(child[k].nominal_mass());
                        }
                    }
                }
            }
            // Different sides and suffix classes have disjoint support.
            for (int k = first; k < 2; ++k)
                result[match && k].error += error[k] * error[k];
        }
        for (auto &channel : result)
            channel.error = finite_value(std::sqrt(channel.error));
        return result;
    }

    RealInterval selected_mass(const Diagram &d, Pattern pattern)
    {
        if (pattern.find('?') == Pattern::npos)
            return word_mass(d, pattern);
        Pairs pairs;
        return contract(d, d, pattern, pairs)[1].mass();
    }

    std::optional<RealInterval> normalized(const Diagram &d, Pattern pattern, Real error)
    {
        Pairs pairs;
        const auto &root = contract<true>(d, d, pattern, pairs);
        const auto [lo, hi] =
            expand(pattern.find('?') == Pattern::npos ? word_mass(d, pattern) : root[1].mass(), error);
        const auto [other_lo, other_hi] =
            expand(root[0].mass(), pattern.find_first_not_of('?') == Pattern::npos ? 0 : error);
        const Real lower = std::max(lo, 1 - other_hi);
        const Real upper = std::min(hi, 1 - other_lo);
        if (lower <= upper)
            return RealInterval{lower, upper};

        // A unit state such as a Bell pair can narrowly miss unit mass.
        // Normalize the closest pair of endpoints only within this tolerance.
        constexpr Real normalization_tolerance = 1e-14;
        if (lower - upper > normalization_tolerance)
            return std::nullopt;
        const Real p = lo > 1 - other_lo ? lo / (lo + other_lo) : hi / (hi + other_hi);
        return RealInterval{p, p};
    }

    // Build children before attaching them. The parent index then has no
    // ancestors to invalidate. Never return the shared terminal as an owning root.
    std::unique_ptr<Diagram> filtered(const Diagram &d, Pattern pattern, const Interval &scale,
                                      std::unordered_map<const Diagram *, Diagram *> &copies)
    {
        auto result = std::make_unique<Diagram>(d.height);
        if (d.height == 0)
            return result;
        for (bool bit : {false, true})
        {
            if (!accepts(pattern.front(), bit))
                continue;
            for (const auto &edge : bit ? d.right : d.left)
            {
                if (edge.x == absi::zero)
                    continue;
                const auto &x = checked(edge.x);
                const auto weight = scale == absi::one ? x : x * scale;
                auto &child = copies[edge.d];
                if (!child)
                    child = edge.d->height == 0
                                ? Diagram::eig0(0)
                                : filtered(*edge.d, pattern.substr(1), absi::one, copies).release();
                if (bit)
                    result->righto(child, weight);
                else
                    result->lefto(child, weight);
            }
        }
        return result;
    }
} // namespace

RealInterval measurement::mass(const Diagram &d, Pattern pattern)
{
    validate(d, pattern);
    return selected_mass(d, pattern);
}

RealInterval measurement::l2_distance(const Diagram &a, const Diagram &b)
{
    if (a.height != b.height)
        throw std::invalid_argument("Cannot compare diagrams of different heights");
    const std::string all(a.height, '?');
    Pairs pairs;
    const auto &left = contract(a, a, all, pairs)[1];
    const auto &right = contract(b, b, all, pairs)[1];
    const Real overlap = contract(a, b, all, pairs)[1].gram.real();
    const Real squared = finite_value(left.nominal_mass() + right.nominal_mass() - 2 * overlap);
    const Real distance = std::sqrt(std::max(0., squared));
    const Real error = left.error + right.error;
    return {std::max(0., distance - error), finite_value(distance + error)};
}

std::optional<RealInterval> measurement::probability(const Diagram &d, Pattern pattern, Real l2_error)
{
    validate(d, pattern);
    if (!std::isfinite(l2_error) || l2_error < 0)
        throw std::invalid_argument("Expected a finite nonnegative L2 error");
    return normalized(d, pattern, l2_error);
}

std::unique_ptr<Diagram> measurement::project(const Diagram &d, Pattern pattern)
{
    validate(d, pattern);
    std::unordered_map<const Diagram *, Diagram *> copies;
    return filtered(d, pattern, absi::one, copies);
}

measurement::Selection measurement::postselect(const Diagram &d, Pattern pattern, Input input)
{
    validate(d, pattern);
    const auto p =
        input == Input::Normalized ? normalized(d, pattern, 0) : std::optional{selected_mass(d, pattern)};
    if (!p)
        throw std::domain_error("Measurement bounds inconsistent with normalization");
    const auto [lower, upper] = *p;
    if (lower == 0)
        return {*p, nullptr};

    const Interval scale{RealInterval{1 / std::sqrt(upper), 1 / std::sqrt(lower)}, RealInterval{0, 0}};
    std::unordered_map<const Diagram *, Diagram *> copies;
    return {*p, filtered(d, pattern, scale, copies)};
}
