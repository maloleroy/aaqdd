#include <root_error.h>

#include <algorithm>
#include <array>
#include <cmath>
#include <queue>
#include <string_view>
#include <tuple>
#include <unordered_map>

namespace
{
    using namespace root_error;
    using Node = const Diagram *;

    // Lower bounds on supports in directions +real, -real, +imag, -imag
    // can cross. All actual rectangles and outward movements use Interval.
    using Faces = std::array<Real, 4>;

    Faces supports(const Interval &box)
    {
        return {box.max_real(), -box.min_real(), box.max_imag(), -box.min_imag()};
    }

    void validate(const Interval &box)
    {
        for (Real endpoint : supports(box))
            if (!std::isfinite(endpoint))
                throw std::invalid_argument("Expected finite endpoints");
        if (box.min_real() > box.max_real() || box.min_imag() > box.max_imag())
            throw std::invalid_argument("Expected ordered endpoints");
    }

    Real radius_sq(const Interval &box)
    {
        const auto radius = std::get<1>(box.squared_modulus());
        if (!std::isfinite(radius))
            throw std::overflow_error("Root error exceeds the floating-point range");
        return radius;
    }

    // Monotone extension of Cartesian multiplication to crossed lower bounds.
    Real scale(Real lo, Real hi, Real pos, Real neg)
    {
        auto at = [&](Real t)
        {
            return t < 0 ? -t * neg : t * pos;
        };
        return std::max(at(lo), at(hi));
    }

    Faces multiply_lower(const Interval &w, const Faces &x)
    {
        const Real a = w.min_real(), b = w.max_real(), c = w.min_imag(), d = w.max_imag();
        const auto &[r, l, t, u] = x;
        return {scale(a, b, r, l) + scale(c, d, u, t), scale(a, b, l, r) + scale(c, d, t, u),
                scale(a, b, t, u) + scale(c, d, r, l), scale(a, b, u, t) + scale(c, d, l, r)};
    }

    // Each face moves outward by a nonnegative amount. Clip roundoff at zero.
    Interval movement(const Interval &upper, const Faces &lower)
    {
        auto delta = supports(upper);
        for (size_t i = 0; i < delta.size(); ++i)
            delta[i] = std::max(delta[i] - lower[i], 0.);
        return {-delta[1], -delta[3], delta[0], delta[2]};
    }

    Interval intersect(const Interval &a, const Interval &b)
    {
        return {std::max(a.min_real(), b.min_real()), std::max(a.min_imag(), b.min_imag()),
                std::min(a.max_real(), b.max_real()), std::min(a.max_imag(), b.max_imag())};
    }

    struct Bounds
    {
        Faces lower{};
        Interval upper, change;
    };

    using Profile = std::unordered_map<Node, Bounds>;
    using Sides = std::array<Interval, 2>;
    using Targets = std::unordered_map<Node, Sides>;

    struct Graph
    {
        Diagram::Layers layers;

        explicit Graph(const Diagram &root) : layers(root.layers())
        {
            for (const auto &level : layers)
                for (Node node : level)
                    for (auto *edges : {&node->left, &node->right})
                        for (const auto &edge : *edges)
                        {
                            if (!node->height || edge.d->height != node->height - 1)
                                throw std::invalid_argument("Edges must descend exactly one level");
                            validate(edge.x);
                        }
        }

        Bounds row(Node node, size_t side, const Profile &children, bool propagate) const
        {
            Bounds sum;
            for (const auto &edge : side ? node->right : node->left)
            {
                const auto &child = children.at(edge.d);
                const auto lower = multiply_lower(edge.x, child.lower);
                for (size_t i = 0; i < lower.size(); ++i)
                    sum.lower[i] += lower[i];
                sum.upper = sum.upper + edge.x * child.upper;
                if (propagate)
                    sum.change = sum.change + edge.x * child.change;
            }
            if (propagate)
                sum.change = intersect(sum.change, movement(sum.upper, sum.lower));
            return sum;
        }

        // Synchronize all nodes at one depth on the same prefix bit. Keep
        // old lower and new upper supports together with their movement.
        Profile profile(std::string_view prefix, size_t cut = 0, const Targets &targets = {}) const
        {
            Profile values;
            for (Node leaf : layers[0])
                values[leaf] = {supports(absi::one), absi::one, {}};
            for (size_t h = 1; h < layers.size(); ++h)
            {
                size_t depth = layers.size() - h - 1;
                char bit = depth < prefix.size() ? prefix[depth] : '?';
                for (Node node : layers[h])
                {
                    auto side = [&](size_t b)
                    {
                        Bounds v = row(node, b, values, cut && h > cut);
                        if (h == cut && targets.contains(node))
                        {
                            v.upper = targets.at(node)[b];
                            v.change = movement(v.upper, v.lower);
                        }
                        return v;
                    };
                    Bounds v = side(bit == '1');
                    if (bit == '?')
                    {
                        const Bounds other = side(1);
                        for (size_t i = 0; i < v.lower.size(); ++i)
                            v.lower[i] = std::min(v.lower[i], other.lower[i]);
                        v.upper = v.upper | other.upper;
                        v.change = v.change | other.change;
                    }
                    values.emplace(node, std::move(v));
                }
            }
            return values;
        }

        Bounds root(std::string_view prefix, size_t cut = 0, const Targets &targets = {}) const
        {
            return profile(prefix, cut, targets).at(layers.back().front());
        }
    };

    using Columns = std::array<Interval, 4>;
    using Influence = std::unordered_map<Node, Columns>;

    Interval transform(const Columns &matrix, const Interval &change)
    {
        const auto amounts = supports(change);
        Interval result;
        for (size_t i = 0; i < amounts.size(); ++i)
            result = result + matrix[i] * amounts[i];
        return result;
    }

    Influence influences(const Graph &graph, size_t height)
    {
        const Columns identity{Interval(0, 0, 1, 0), Interval(-1, 0, 0, 0), Interval(0, 0, 0, 1),
                               Interval(0, -1, 0, 0)};
        Influence current{{graph.layers.back().front(), identity}};
        for (size_t h = graph.layers.size() - 1; h > height; --h)
        {
            // Sum all incoming occurrences before maximizing over the bit.
            Influence left, right;
            for (const auto &[node, matrix] : current)
                for (bool bit : {false, true})
                    for (const auto &edge : bit ? node->right : node->left)
                    {
                        auto &dest = (bit ? right : left)[edge.d];
                        for (size_t i = 0; i < 4; ++i)
                            dest[i] = dest[i] + transform(matrix, edge.x * identity[i]);
                    }
            for (Node node : graph.layers[h - 1])
                for (size_t i = 0; i < 4; ++i)
                    left[node][i] = left[node][i] | right[node][i];
            current = std::move(left);
        }
        return current;
    }

    // Cache the unrestricted cut bounds once, including for partition search.
    struct Cut
    {
        Graph graph;
        size_t height;
        std::vector<std::array<Bounds, 2>> rows;

        Cut(const Diagram &root, size_t h, bool by_side) : graph(root), height(h)
        {
            if (!h || h >= root.height)
                throw std::invalid_argument("Choose a positive height below the root");
            const auto values = graph.profile({});
            for (Node node : graph.layers[h])
            {
                auto &pair = rows.emplace_back();
                for (size_t b : {0, 1})
                {
                    pair[b] = graph.row(node, b, values, false);
                    if (!by_side)
                        pair[b].upper = values.at(node).upper;
                }
            }
        }

        Targets replacements(const Groups &groups) const
        {
            selection::validate_groups(groups, rows.size());
            Targets targets;
            for (const auto &group : groups)
            {
                Sides boxes;
                for (size_t b : {0, 1})
                {
                    boxes[b] = rows[group.front()][b].upper;
                    for (size_t i : group)
                        boxes[b] = boxes[b] | rows[i][b].upper;
                }
                for (size_t i : group)
                    targets.emplace(graph.layers[height][i], boxes);
            }
            return targets;
        }
    };

    struct Search
    {
        Cut cut;
        std::optional<Graph> reference;
        std::optional<size_t> limit;

        Search(const Diagram &root, size_t h, Options options)
            : cut(root, h, options.by_side), limit(options.max_splits)
        {
            if (options.reference)
            {
                if (options.reference->height != root.height)
                    throw std::invalid_argument("Reference height must match");
                reference.emplace(*options.reference);
            }
        }

        Score run(const Groups &groups) const
        {
            const auto targets = cut.replacements(groups);
            auto upper = [&](std::string_view prefix)
            {
                const auto value = cut.graph.root(prefix, cut.height, targets);
                if (reference)
                    return radius_sq(value.upper + -reference->root(prefix).upper);
                // For a full word, measure the actual rounded endpoint changes.
                if (prefix.size() == cut.graph.layers.size() - 1)
                    return radius_sq(movement(value.upper, value.lower));
                return radius_sq(value.change);
            };

            size_t n = cut.graph.layers.size() - 1;
            std::string witness(n, '0');
            Real lower = upper(witness);
            size_t splits = 0;
            std::priority_queue<std::pair<Real, std::string>> frontier;
            frontier.emplace(upper(""), "");
            while (!frontier.empty() && frontier.top().first > lower && (!limit || splits < *limit))
            {
                auto prefix = frontier.top().second;
                frontier.pop();
                ++splits;
                // The left child's zero completion is already witnessed.
                auto word = prefix + '1';
                word.resize(n, '0');
                if (Real value = upper(word); value > lower)
                {
                    lower = value;
                    witness = word;
                }
                if (prefix.size() + 1 < n)
                    for (char bit : {'0', '1'})
                    {
                        auto child = prefix + bit;
                        if (Real bound = upper(child); bound > lower)
                            frontier.emplace(bound, child);
                    }
            }
            Real best = frontier.empty() ? lower : std::max(lower, frontier.top().first);
            return {groups, lower, best, witness, splits};
        }
    };
}

void root_error::pair_bounds(const Diagram &root, size_t height, const Visitor &visit, bool by_side)
{
    const Cut cut(root, height, by_side);
    const auto influence = influences(cut.graph, height);
    const auto &nodes = cut.graph.layers[height];
    for (size_t i = 0; i < nodes.size(); ++i)
        for (size_t j = i + 1; j < nodes.size(); ++j)
        {
            Real worst = 0;
            for (size_t b : {0, 1})
            {
                const auto &a = cut.rows[i][b], &other = cut.rows[j][b];
                const auto target = a.upper | other.upper;
                const auto da = transform(influence.at(nodes[i]), movement(target, a.lower));
                const auto db = transform(influence.at(nodes[j]), movement(target, other.lower));
                worst = std::max(worst, radius_sq(da + db));
            }
            visit(i, j, worst);
        }
}

root_error::Score root_error::score(const Diagram &root, size_t height, const Groups &groups, Options options)
{
    return Search(root, height, options).run(groups);
}

std::vector<root_error::Score> root_error::rank(const Diagram &root, size_t height, Options options,
                                                std::optional<size_t> width)
{
    const Search search(root, height, options);
    const size_t count = search.cut.rows.size();
    if (count < 2 || (width && (!*width || *width >= count)))
        throw std::invalid_argument("Width must be positive and smaller than the cut");
    std::vector<Score> scores;
    if (!width || *width == count - 1)
    {
        for (size_t i = 0; i < count; ++i)
            for (size_t j = i + 1; j < count; ++j)
                scores.push_back(search.run({{i, j}}));
    }
    else
    {
        // Introduce blocks in first-visit order to avoid label permutations.
        Groups blocks;
        auto extend = [&](auto &self, size_t i) -> void
        {
            if (i == count)
            {
                Groups groups;
                for (const auto &block : blocks)
                    if (block.size() > 1)
                        groups.push_back(block);
                scores.push_back(search.run(groups));
                return;
            }
            if (blocks.size() + count - i > *width)
                for (size_t b = 0; b < blocks.size(); ++b)
                {
                    blocks[b].push_back(i);
                    self(self, i + 1);
                    blocks[b].pop_back();
                }
            if (blocks.size() < *width)
            {
                blocks.push_back({i});
                self(self, i + 1);
                blocks.pop_back();
            }
        };
        extend(extend, 0);
    }
    std::sort(scores.begin(), scores.end(), [](const Score &a, const Score &b)
              { return std::tie(a.upper_sq, a.groups) < std::tie(b.upper_sq, b.groups); });
    return scores;
}

ampl::Real root_error::final_error_sq(const Diagram &reference, const Diagram &result, const Matrix &matrix,
                                      bool widening)
{
    if (reference.height != result.height || matrix.height() != result.height)
        throw std::invalid_argument("Matrix and graphs must have matching dimensions");

    const auto old = reference.evaluate();
    auto errors = result.evaluate();
    for (size_t i = 0; i < matrix.size(); ++i)
    {
        validate(old[i]);
        validate(errors[i]);
        if (widening && !errors[i].contains_interval(old[i]))
            throw std::invalid_argument("Widening requires nested inputs");
        errors[i] = widening ? movement(errors[i], supports(old[i])) : errors[i] + -old[i];
    }
    Real worst = 0;
    for (size_t i = 0; i < matrix.size(); ++i)
    {
        Interval sum;
        for (size_t j = 0; j < matrix.size(); ++j)
        {
            const Interval weight(matrix(i, j));
            validate(weight);
            sum = sum + weight * errors[j];
        }
        worst = std::max(worst, radius_sq(sum));
    }
    return worst;
}
