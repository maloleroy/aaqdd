#include <reduction.h>

#include <algorithm>
#include <cmath>
#include <memory>

using diagram::Diagram;

namespace
{
    Diagram *uniform_ones(size_t height)
    {
        if (height == 0)
            return Diagram::eig0(0);
        auto *result = new Diagram(height);
        auto *child = uniform_ones(height - 1);
        result->lefto(child);
        result->righto(child);
        return result;
    }

    Diagram *uniform_enclosure(size_t height, const Interval &left, const Interval &right)
    {
        auto *result = new Diagram(height);
        if (left == absi::zero && right == absi::zero)
            return result;
        auto *child = uniform_ones(height - 1);
        result->lefto(child, left);
        result->righto(child, right);
        return result;
    }

    Diagram *uniform_enclosure(size_t height, const Interval &box)
    {
        return uniform_enclosure(height, box, box);
    }

    // Index coefficient rows by a binary prefix. Across the middle qubit,
    // weighted edges select shared computational-basis suffixes.
    class CoefficientTable
    {
        const diagram::Evaluation &values;
        const size_t suffix_bits;
        std::vector<std::vector<Diagram *>> basis;

        Diagram *suffix(size_t height, size_t word)
        {
            if (height == 0)
                return Diagram::eig0(0);
            auto &node = basis[height][word];
            if (!node)
            {
                const auto half = pwrtwo(height - 1);
                auto child = suffix(height - 1, word % half);
                node = new Diagram(height);
                if (word < half)
                    node->lefto(child);
                else
                    node->righto(child);
            }
            return node;
        }

    public:
        explicit CoefficientTable(const diagram::Evaluation &values)
            : values(values), suffix_bits(values.height() / 2), basis(suffix_bits + 1)
        {
            for (size_t h = 1; h <= suffix_bits; ++h)
                basis[h].resize(pwrtwo(h));
        }

        Diagram *prefix(size_t height, size_t offset)
        {
            auto node = std::make_unique<Diagram>(height);
            const auto half = pwrtwo(height - 1);
            if (height > suffix_bits + 1)
            {
                node->lefto(prefix(height - 1, offset));
                node->righto(prefix(height - 1, offset + half));
            }
            else
            {
                for (size_t j = 0; j < half; ++j)
                {
                    if (values[offset + j] != absi::zero)
                        node->lefto(suffix(suffix_bits, j), values[offset + j]);
                    if (values[offset + half + j] != absi::zero)
                        node->righto(suffix(suffix_bits, j), values[offset + half + j]);
                }
            }
            return node.release();
        }
    };

}

void reduction::cut_dead_branches(Diagram *d)
{
    for (size_t height = 1; height <= d->height; ++height)
        for (auto *node : d->get_node_pointers_at_height(height))
            node->remove_dead_children();
}

size_t reduction::max_nodes_per_level(
    Diagram *d,
    size_t max_nodes,
    selection::MergeesChoiceStrategy strategy)
{
    if (d == nullptr)
        throw std::invalid_argument("Cannot reduce a null diagram");
    if (max_nodes == 0)
        throw std::invalid_argument("The node budget must be at least one");

    size_t merges = 0;
    // Merging at one level can introduce fresh nodes at every lower level.
    for (size_t level = d->height; level > 1; --level)
    {
        const size_t height = level - 1;
        while (d->count_nodes_at_height(height) > max_nodes)
        {
            // Stay in the small-state regime: materializing all coefficients
            // above it would defeat the purpose of a structural budget.
            if (d->height <= 8 && pwrtwo(d->height / 2) <= max_nodes)
            {
                const auto values = d->evaluate();
                d->replace_contents(CoefficientTable(values).prefix(d->height, 0));
                return 0;
            }
            const auto mergees = selection::get_mergees_at_height(height, d, strategy);
            auto *result = force_merge(*mergees.a, *mergees.b);
            d->replace_nodes_at_height(height, mergees.a, mergees.b, result);
            ++merges;
        }
    }
    return merges;
}

void reduction::enclose_unitary_image(Diagram *d, size_t gate_qubits)
{
    if (d == nullptr)
        throw std::invalid_argument("Cannot transform a null diagram");
    if (gate_qubits >= sizeof(size_t) * 8)
        throw std::overflow_error("Gate arity is too large");

    const auto input = d->enclosure();
    const double max_real = std::max(std::abs(input.min_real()), std::abs(input.max_real()));
    const double max_imag = std::max(std::abs(input.min_imag()), std::abs(input.max_imag()));
    const double max_modulus = std::hypot(max_real, max_imag);
    const double row_l1_bound = std::sqrt(static_cast<double>(size_t{1} << gate_qubits));
    const double bound = max_modulus * row_l1_bound;
    const absi::Interval enclosure(
        cartesian::RealInterval{-bound, bound},
        cartesian::RealInterval{-bound, bound});
    d->replace_contents(uniform_enclosure(d->height, enclosure));
}

void reduction::enclose_normalized_state(Diagram *d)
{
    if (d == nullptr || d->height == 0)
        throw std::invalid_argument("A normalized enclosure needs a nonterminal root");
    d->replace_contents(uniform_enclosure(d->height, absi::unit_box));
}

Diagram *reduction::force_merge(const Diagram &a, const Diagram &b, bool by_side)
{
    if (a.height != b.height)
        throw std::invalid_argument("Trying to merge diagrams with different heights");

    // A coefficient-wise merge can reintroduce correlations both inside an
    // additive operand and through additive parents after redirection. The
    // compact uniform enclosure is monotone under every incoming coefficient,
    // so it is the sound general join for additive diagrams.
    if (a.height == 0)
        return new Diagram(0);
    if (by_side)
        return uniform_enclosure(a.height,
                                 a.enclosure_side(diagram::Left) | b.enclosure_side(diagram::Left),
                                 a.enclosure_side(diagram::Right) | b.enclosure_side(diagram::Right));
    auto &mutable_a = const_cast<Diagram &>(a);
    auto &mutable_b = const_cast<Diagram &>(b);
    return uniform_enclosure(a.height, mutable_a.enclosure() | mutable_b.enclosure());
}

std::unique_ptr<Diagram> reduction::apply_groups(const Diagram &root, size_t height,
                                                 const selection::Groups &groups, bool by_side)
{
    if (height == 0 || height >= root.height)
        throw std::invalid_argument("Choose a positive height below the root");
    std::unique_ptr<Diagram> result(root.clone());
    const auto cut = result->get_node_pointers_at_height(height);
    selection::validate_groups(groups, cut.size());
    // Successive hulls on one level give the same enclosure as one group hull.
    for (const auto &group : groups)
    {
        auto *merged = cut[group.front()];
        for (size_t i = 1; i < group.size(); ++i)
        {
            auto *next = cut[group[i]];
            auto *joined = force_merge(*merged, *next, by_side);
            result->replace_nodes_at_height(height, merged, next, joined);
            merged = joined;
        }
    }
    return result;
}
