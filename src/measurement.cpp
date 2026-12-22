#include <measurement.h>

#include <algorithm>
#include <array>
#include <cfenv>
#include <cmath>
#include <numeric>
#include <string>
#include <unordered_map>

#ifdef __clang__
#pragma STDC FENV_ACCESS ON
#endif

namespace
{
    using diagram::Diagram;
    using measurement::Bounds;
    using Pattern = std::string_view;

    // Only this translation unit uses dynamic rounding. Never call the
    // simulator's complex arithmetic while computing these bounds.
    class RoundUp
    {
        int previous = std::fegetround();

    public:
        RoundUp()
        {
            if (previous == -1 || std::fesetround(FE_UPWARD) != 0)
                throw std::runtime_error("Directed rounding unavailable");
        }

        ~RoundUp()
        {
            std::fesetround(previous);
        }
    };

    double finite_value(double x)
    {
        if (!std::isfinite(x))
            throw std::overflow_error("Nonfinite measurement arithmetic");
        return x;
    }

    Bounds operator+(Bounds a, Bounds b)
    {
        return {-finite_value(-a.lower - b.lower), finite_value(a.upper + b.upper)};
    }

    Bounds operator-(Bounds a)
    {
        return {-a.upper, -a.lower};
    }

    Bounds operator*(Bounds a, Bounds b)
    {
        auto supremum = [](Bounds x, Bounds y)
        {
            return finite_value(
                std::max({x.lower * y.lower, x.lower * y.upper, x.upper * y.lower, x.upper * y.upper}));
        };
        return {-supremum(-a, b), supremum(a, b)};
    }

    double sqrt_lower(double x)
    {
        const double r = std::sqrt(x);
        return r * r <= x ? r : std::nextafter(r, 0.);
    }

    Bounds square(Bounds a)
    {
        const double lo = std::max({0., a.lower, -a.upper});
        const double hi = std::max(-a.lower, a.upper);
        return {-(-lo * lo), finite_value(hi * hi)};
    }

    // Expand a norm interval before squaring it, even for the lower endpoint.
    Bounds expand(Bounds mass, double radius)
    {
        if (radius == 0)
            return mass;
        return square({-(-sqrt_lower(mass.lower) + radius), std::sqrt(mass.upper) + radius});
    }

    struct Box
    {
        Bounds real{};
        Bounds imag{};

        Box conjugate() const
        {
            return {real, -imag};
        }
    };

    Box operator+(Box a, Box b)
    {
        return {a.real + b.real, a.imag + b.imag};
    }

    Box operator*(Box a, Box b)
    {
        return {a.real * b.real + -(a.imag * b.imag), a.real * b.imag + a.imag * b.real};
    }

    Box rectangle(const absi::Interval &x)
    {
        if (!(x.min_real() <= x.max_real() && x.min_imag() <= x.max_imag()) ||
            !std::isfinite(x.min_real()) || !std::isfinite(x.max_real()) ||
            !std::isfinite(x.min_imag()) || !std::isfinite(x.max_imag()))
            throw std::invalid_argument("Invalid measurement weight");
        return {{x.min_real(), x.max_real()}, {x.min_imag(), x.max_imag()}};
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
    Box amplitude(const Diagram &d, Pattern pattern, std::unordered_map<const Diagram *, Box> &cache)
    {
        if (d.height == 0)
            return {{1, 1}};
        auto [it, fresh] = cache.try_emplace(&d);
        Box &result = it->second;
        if (fresh)
            for (const auto &edge : pattern.front() == '0' ? d.left : d.right)
                result = result + rectangle(edge.x) * amplitude(*edge.d, pattern.substr(1), cache);
        return result;
    }

    Bounds word_mass(const Diagram &d, Pattern pattern)
    {
        std::unordered_map<const Diagram *, Box> cache;
        const auto z = amplitude(d, pattern, cache);
        return square(z.real) + square(z.imag);
    }

    // Split a weight into a point and componentwise uncertainty. The rounded
    // midpoint may be asymmetric, so measure both distances to it.
    struct Weight
    {
        Box point;
        double magnitude;
        double uncertainty;
    };

    Weight split(const absi::Interval &x)
    {
        const auto [re, im] = rectangle(x);
        const double a = std::clamp(std::midpoint(re.lower, re.upper), re.lower, re.upper);
        const double b = std::clamp(std::midpoint(im.lower, im.upper), im.lower, im.upper);
        const double u = std::max(a - re.lower, re.upper - a);
        const double v = std::max(b - im.lower, im.upper - b);
        return {{{a, a}, {b, b}}, std::abs(a) + std::abs(b), u + v};
    }

    struct Channel
    {
        Box gram;
        // Only used on diagonal pairs. L2 bound on the amplitude deviations
        // from the midpoint graph, allowing independent choices per word.
        double error = 0;

        Bounds nominal_mass() const
        {
            if (gram.real.upper < 0)
                throw std::domain_error("Negative Gram diagonal");
            return {std::max(0., gram.real.lower), gram.real.upper};
        }

        Bounds mass() const
        {
            return expand(nominal_mass(), error);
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
            result[1].gram.real = {1, 1};
            return result;
        }

        for (bool bit : {false, true})
        {
            const auto &left = bit ? a.right : a.left;
            const auto &right = bit ? b.right : b.left;
            const bool match = accepts(pattern.front(), bit);
            if ((!match && !with_complement) || left.empty() || right.empty())
                continue;
            std::array<double, 2> error{};
            for (const auto &e : left)
            {
                const auto x = split(e.x);
                for (const auto &f : right)
                {
                    const auto product = x.point.conjugate() * split(f.x).point;
                    const auto &child = contract<with_complement>(*e.d, *f.d, pattern.substr(1), pairs);
                    for (int k = first; k < 2; ++k)
                    {
                        auto &out = result[match && k];
                        out.gram = out.gram + product * child[k].gram;
                        // Charge each occurrence exactly once, including
                        // parallel edges to the same child.
                        if (&e == &f)
                        {
                            error[k] += (x.magnitude + x.uncertainty) * child[k].error +
                                        x.uncertainty * std::sqrt(child[k].nominal_mass().upper);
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

    Bounds selected_mass(const Diagram &d, Pattern pattern)
    {
        if (pattern.find('?') == Pattern::npos)
            return word_mass(d, pattern);
        Pairs pairs;
        return contract(d, d, pattern, pairs)[1].mass();
    }

    std::optional<Bounds> normalized(const Diagram &d, Pattern pattern, double error)
    {
        Pairs pairs;
        const auto &root = contract<true>(d, d, pattern, pairs);
        const auto selected =
            expand(pattern.find('?') == Pattern::npos ? word_mass(d, pattern) : root[1].mass(), error);
        const auto rejected =
            expand(root[0].mass(), pattern.find_first_not_of('?') == Pattern::npos ? 0 : error);
        const auto other = Bounds{1, 1} + -rejected;
        Bounds p{std::max(selected.lower, other.lower), std::min(selected.upper, other.upper)};
        if (p.lower > p.upper)
            return std::nullopt;
        return p;
    }

    // Build children before attaching them. The parent index then has no
    // ancestors to invalidate. Never return the shared terminal as an owning root.
    std::unique_ptr<Diagram> filtered(const Diagram &d, Pattern pattern, Bounds scale,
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
                const auto [re, im] = rectangle(edge.x);
                const auto r = re * scale;
                const auto i = im * scale;
                const absi::Interval weight(r.lower, i.lower, r.upper, i.upper);
                auto &child = copies[edge.d];
                if (!child)
                    child = edge.d->height == 0
                                ? Diagram::eig0(0)
                                : filtered(*edge.d, pattern.substr(1), {1, 1}, copies).release();
                if (bit)
                    result->righto(child, weight);
                else
                    result->lefto(child, weight);
            }
        }
        return result;
    }
}

Bounds measurement::mass(const Diagram &d, Pattern pattern)
{
    validate(d, pattern);
    RoundUp mode;
    return selected_mass(d, pattern);
}

Bounds measurement::l2_distance(const Diagram &a, const Diagram &b)
{
    if (a.height != b.height)
        throw std::invalid_argument("Cannot compare diagrams of different heights");
    RoundUp mode;
    const std::string all(a.height, '?');
    Pairs pairs;
    const auto &left = contract(a, a, all, pairs)[1];
    const auto &right = contract(b, b, all, pairs)[1];
    const auto overlap = contract(a, b, all, pairs)[1].gram.real;
    const auto squared = left.nominal_mass() + right.nominal_mass() + -(overlap + overlap);
    if (squared.upper < 0)
        throw std::domain_error("Negative squared distance");
    const auto error = left.error + right.error;
    return {std::max(0., -(-sqrt_lower(std::max(0., squared.lower)) + error)),
            finite_value(std::sqrt(squared.upper) + error)};
}

std::optional<Bounds> measurement::probability(const Diagram &d, Pattern pattern, double l2_error)
{
    validate(d, pattern);
    if (!std::isfinite(l2_error) || l2_error < 0)
        throw std::invalid_argument("Expected a finite nonnegative L2 error");
    RoundUp mode;
    return normalized(d, pattern, l2_error);
}

std::unique_ptr<Diagram> measurement::project(const Diagram &d, Pattern pattern)
{
    validate(d, pattern);
    RoundUp mode;
    std::unordered_map<const Diagram *, Diagram *> copies;
    return filtered(d, pattern, {1, 1}, copies);
}

measurement::Selection measurement::postselect(const Diagram &d, Pattern pattern, Input input)
{
    validate(d, pattern);
    RoundUp mode;
    const auto p = input == Input::Normalized ? normalized(d, pattern, 0)
                                              : std::optional{selected_mass(d, pattern)};
    if (!p)
        throw std::domain_error("Measurement bounds inconsistent with normalization");
    if (p->lower == 0)
        return {*p, nullptr};

    const Bounds scale{-(-1. / std::sqrt(p->upper)), finite_value(1. / sqrt_lower(p->lower))};
    std::unordered_map<const Diagram *, Diagram *> copies;
    return {*p, filtered(d, pattern, scale, copies)};
}
