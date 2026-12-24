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
    using Q = Rational;
    using Node = const Diagram *;
    using Edge = diagram::Branch;

    // Supports in the directions +real, -real, +imag, -imag. Lower
    // bounds on supports may cross, so they cannot be stored as Intervals.
    struct Faces
    {
        std::array<Q, 4> value{};

        Faces operator+(const Faces &b) const
        {
            Faces result;
            for (size_t i = 0; i < 4; ++i)
                result.value[i] = value[i] + b.value[i];
            return result;
        }

        Faces operator-(const Faces &b) const
        {
            Faces result;
            for (size_t i = 0; i < 4; ++i)
                result.value[i] = value[i] - b.value[i];
            return result;
        }

        Faces reflected() const
        {
            return {value[1], value[0], value[3], value[2]};
        }

        Faces hull(const Faces &b) const
        {
            Faces result;
            for (size_t i = 0; i < 4; ++i)
                result.value[i] = std::max(value[i], b.value[i]);
            return result;
        }

        Faces meet(const Faces &b) const
        {
            Faces result;
            for (size_t i = 0; i < 4; ++i)
                result.value[i] = std::min(value[i], b.value[i]);
            return result;
        }

        Q radius_sq() const
        {
            const Q &x = std::max(value[0], value[1]);
            const Q &y = std::max(value[2], value[3]);
            return x * x + y * y;
        }
    };

    Faces lift(const Interval &w)
    {
        const double a = w.min_real(), b = w.max_real(), c = w.min_imag(), d = w.max_imag();
        if (!std::isfinite(a) || !std::isfinite(b) || !std::isfinite(c) || !std::isfinite(d) || a > b ||
            c > d)
            throw std::invalid_argument("Expected a finite Cartesian rectangle");
        return {Q(b), Q(-a), Q(d), Q(-c)};
    }

    // Monotone extension of Cartesian multiplication to support bounds.
    Q scale(const Q &lo, const Q &hi, const Q &pos, const Q &neg)
    {
        auto at = [&](const Q &t) -> Q
        {
            if (t < 0)
                return -t * neg;
            return t * pos;
        };
        return std::max(at(lo), at(hi));
    }

    Faces multiply(const Faces &weight, const Faces &x)
    {
        const auto &[b, minus_a, d, minus_c] = weight.value;
        const Q a = -minus_a, c = -minus_c;
        const auto &[r, l, t, u] = x.value;
        return {scale(a, b, r, l) + scale(c, d, u, t), scale(a, b, l, r) + scale(c, d, t, u),
                scale(a, b, t, u) + scale(c, d, r, l), scale(a, b, u, t) + scale(c, d, l, r)};
    }

    struct Bounds
    {
        Faces lower, upper, movement;
    };

    using Profile = std::unordered_map<Node, Bounds>;
    using Sides = std::array<Faces, 2>;
    using Targets = std::unordered_map<Node, Sides>;

    // Cache exact weights by occurrence. The diagram owns all nodes and edges.
    struct Graph
    {
        Diagram::Layers layers;
        std::unordered_map<const Edge *, Faces> weights;

        explicit Graph(const Diagram &root) : layers(root.layers())
        {
            for (const auto &level : layers)
                for (Node node : level)
                    for (auto *edges : {&node->left, &node->right})
                        for (const auto &edge : *edges)
                        {
                            if (!node->height || edge.d->height != node->height - 1)
                                throw std::invalid_argument("Edges must descend exactly one level");
                            weights.emplace(&edge, lift(edge.x));
                        }
        }

        Bounds row(Node node, size_t side, const Profile &children, bool propagate) const
        {
            Bounds sum;
            for (const auto &edge : side ? node->right : node->left)
            {
                const auto &w = weights.at(&edge);
                const auto &child = children.at(edge.d);
                sum.lower = sum.lower + multiply(w, child.lower);
                sum.upper = sum.upper + multiply(w, child.upper);
                if (propagate)
                    sum.movement = sum.movement + multiply(w, child.movement);
            }
            if (propagate)
                sum.movement = sum.movement.meet(sum.upper - sum.lower);
            return sum;
        }

        // Synchronize all nodes at one depth on the same prefix bit. Keep
        // old lower and new upper supports together with their movement.
        Profile profile(std::string_view prefix, size_t cut = 0, const Targets &targets = {}) const
        {
            Profile values;
            const Faces one{1, -1, 0, 0};
            for (Node leaf : layers[0])
                values[leaf] = {one, one, {}};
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
                            v.movement = v.upper - v.lower;
                        }
                        return v;
                    };
                    Bounds v = side(bit == '1');
                    if (bit == '?')
                    {
                        const Bounds other = side(1);
                        v = {v.lower.meet(other.lower), v.upper.hull(other.upper),
                             v.movement.hull(other.movement)};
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

    using Columns = std::array<Faces, 4>;
    using Influence = std::unordered_map<Node, Columns>;

    Faces transform(const Columns &matrix, const Faces &movement)
    {
        Faces result;
        for (size_t i = 0; i < 4; ++i)
            for (size_t j = 0; j < 4; ++j)
                result.value[j] += movement.value[i] * matrix[i].value[j];
        return result;
    }

    Influence influences(const Graph &graph, size_t height)
    {
        Columns identity{};
        for (size_t i = 0; i < 4; ++i)
            identity[i].value[i] = 1;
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
                            dest[i] =
                                dest[i] + transform(matrix, multiply(graph.weights.at(&edge), identity[i]));
                    }
            for (Node node : graph.layers[h - 1])
                for (size_t i = 0; i < 4; ++i)
                    left[node][i] = left[node][i].hull(right[node][i]);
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
                        boxes[b] = boxes[b].hull(rows[i][b].upper);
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
                    return (value.upper + reference->root(prefix).upper.reflected()).radius_sq();
                return value.movement.radius_sq();
            };

            size_t n = cut.graph.layers.size() - 1;
            std::string witness(n, '0');
            Q lower = upper(witness);
            size_t splits = 0;
            std::priority_queue<std::pair<Q, std::string>> frontier;
            frontier.emplace(upper(""), "");
            while (!frontier.empty() && frontier.top().first > lower && (!limit || splits < *limit))
            {
                auto prefix = frontier.top().second;
                frontier.pop();
                ++splits;
                // The left child's zero completion is already witnessed.
                auto word = prefix + '1';
                word.resize(n, '0');
                if (Q value = upper(word); value > lower)
                {
                    lower = value;
                    witness = word;
                }
                if (prefix.size() + 1 < n)
                    for (char bit : {'0', '1'})
                    {
                        auto child = prefix + bit;
                        if (Q bound = upper(child); bound > lower)
                            frontier.emplace(bound, child);
                    }
            }
            Q best = frontier.empty() ? lower : std::max(lower, frontier.top().first);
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
            Q worst = 0;
            for (size_t b : {0, 1})
            {
                const auto &a = cut.rows[i][b], &other = cut.rows[j][b];
                const Faces target = a.upper.hull(other.upper);
                const auto da = transform(influence.at(nodes[i]), target - a.lower);
                const auto db = transform(influence.at(nodes[j]), target - other.lower);
                worst = std::max(worst, (da + db).radius_sq());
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

root_error::Rational root_error::final_error_sq(const Diagram &reference, const Diagram &result,
                                                const Matrix &matrix, bool widening)
{
    if (reference.height != result.height || matrix.size() != result.size())
        throw std::invalid_argument("Matrix and graphs must have matching dimensions");
    Graph old(reference), changed(result);
    std::vector<Faces> errors;
    for (size_t i = 0; i < matrix.size(); ++i)
    {
        if (matrix[i].size() != matrix.size())
            throw std::invalid_argument("Expected a square matrix");
        std::string word(result.height, '0');
        for (size_t bit = 0; bit < word.size(); ++bit)
            word[word.size() - 1 - bit] += (i >> bit) & 1;
        const auto a = old.root(word).upper, b = changed.root(word).upper;
        if (widening && a.hull(b).value != b.value)
            throw std::invalid_argument("Widening requires nested inputs");
        errors.push_back(widening ? b - a : b + a.reflected());
    }
    Q worst = 0;
    for (const auto &row : matrix)
    {
        Faces sum;
        for (size_t j = 0; j < row.size(); ++j)
        {
            const auto &[a, b] = row[j];
            sum = sum + multiply({a, -a, b, -b}, errors[j]);
        }
        worst = std::max(worst, sum.radius_sq());
    }
    return worst;
}
