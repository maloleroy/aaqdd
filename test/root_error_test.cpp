#include <gtest/gtest.h>
#include <reduction.h>
#include <root_error.h>

#include <algorithm>
#include <array>
#include <cmath>
#include <limits>
#include <map>
#include <set>

namespace
{
    using namespace root_error;
    constexpr Options unlimited{.max_splits = std::nullopt};

    Diagram *row(Interval a, Interval b)
    {
        auto *node = new Diagram(1);
        node->lefto(Diagram::eig0(0), a);
        node->righto(Diagram::eig0(0), b);
        return node;
    }

    Diagram *fork_node(Diagram *a, Diagram *b)
    {
        auto *root = new Diagram(a->height + 1);
        root->lefto(a);
        root->righto(b);
        return root;
    }

    // Compare the estimates against every word of the reduced diagram.
    double distance_sq(const Interval &a, const Interval &b, bool farthest)
    {
        if (farthest)
            return std::get<1>((b + -a).squared_modulus());
        double x = std::max({0., a.min_real() - b.min_real(), b.max_real() - a.max_real()});
        double y = std::max({0., a.min_imag() - b.min_imag(), b.max_imag() - a.max_imag()});
        return x * x + y * y;
    }

    void check_scores(Diagram &root, size_t height, bool by_side, Diagram *reference = nullptr)
    {
        const auto old = root.evaluate();
        const auto ref = (reference ? *reference : root).evaluate();
        Options options{.reference = reference, .by_side = by_side};
        std::map<Groups, Score> coarse;
        for (auto &s : rank(root, height, options))
            coarse.emplace(s.groups, s);
        std::map<Groups, double> fast;
        pair_bounds(root, height, [&](size_t i, size_t j, double q) { fast[{{i, j}}] = q; }, by_side);

        options.max_splits = std::nullopt;
        const auto scores = rank(root, height, options);
        const size_t count = root.count_nodes_at_height(height);
        ASSERT_EQ(scores.size(), count * (count - 1) / 2);
        ASSERT_EQ(fast.size(), scores.size());
        for (const auto &s : scores)
        {
            const auto result = reduction::apply_groups(root, height, s.groups, by_side)->evaluate();
            std::vector<double> errors;
            for (size_t i = 0; i < ref.size(); ++i)
            {
                EXPECT_TRUE(result[i].contains_interval(old[i]));
                errors.push_back(distance_sq(ref[i], result[i], reference != nullptr));
            }
            const auto &bound = coarse.at(s.groups);
            const double worst = *std::max_element(errors.begin(), errors.end());
            EXPECT_EQ(bound.lower_sq, errors.at(std::stoul(bound.witness, nullptr, 2)));
            EXPECT_LE(bound.lower_sq, worst);
            EXPECT_LE(worst, bound.upper_sq);
            if (!reference)
                EXPECT_LE(worst, fast.at(s.groups));
            EXPECT_EQ(s.lower_sq, worst);
            EXPECT_EQ(s.upper_sq, worst);
            EXPECT_EQ(s.upper_sq, errors.at(std::stoul(s.witness, nullptr, 2)));
        }
    }

    TEST(RootError, AllTwoBitRows)
    {
        const Interval labels[] = {0, 1, ampl::Amplitude(0, -1), Interval(-1, 0, 2, 1)};
        for (auto a : labels)
            for (auto b : labels)
                for (auto c : labels)
                    for (auto d : labels)
                    {
                        Diagram root(2);
                        auto *x = row(a, b), *y = row(c, d);
                        root.lefto(x, Interval(-2, -1, 1, 0));
                        root.lefto(y, ampl::Amplitude(2, 1));
                        root.righto(x, -1);
                        root.righto(x);
                        root.righto(y, Interval(0, 0, 1, 0));
                        check_scores(root, 1, false);
                    }
    }

    TEST(RootError, SharedAncestorsAndDescendants)
    {
        auto *a = row(ampl::Amplitude(-1, 2), Interval(0, -3, 2, 0));
        auto *b = row(1, 0), *c = row(Interval(-1, 0, 2, 0), ampl::Amplitude(0, 1));
        auto *x = new Diagram(2), *y = new Diagram(2);
        x->lefto(a);
        x->lefto(a, -1);
        x->righto(b, Interval(-1, 1, 0, 2));
        y->lefto(a, ampl::Amplitude(-1, 2));
        y->lefto(c);
        y->righto(b);
        Diagram root(3), empty(3);
        root.lefto(x, ampl::Amplitude(0, 1));
        root.lefto(y, Interval(0, 0, 1, 1));
        root.righto(y);
        root.righto(x, -1);
        for (size_t h : {1, 2})
            for (bool by_side : {false, true})
            {
                check_scores(root, h, by_side);
                check_scores(root, h, by_side, &root);
                check_scores(root, h, by_side, &empty);
            }
    }

    TEST(RootError, HiddenAndRepeatedLosses)
    {
        Diagram root(2);
        Interval range(1, 0, 2, 0);
        root.lefto(row(2, 2), Interval(0, 0, 1, 0));
        root.righto(row(range, range));
        EXPECT_EQ(rank(root, 1).front().upper_sq, 0);
        EXPECT_EQ(rank(root, 1, {.reference = &root}).front().upper_sq, 4);

        Diagram repeated(2);
        auto *zero = new Diagram(1);
        repeated.lefto(zero);
        repeated.lefto(zero, -1);
        repeated.righto(row(1, 1), 0.5);
        EXPECT_EQ(rank(repeated, 1).front().upper_sq, 1);
        auto merged = reduction::apply_groups(repeated, 1, {{0, 1}});
        EXPECT_EQ(merged->left[0].d, merged->left[1].d);
        EXPECT_EQ(merged->evaluate()[0], Interval(-1, 0, 1, 0));
    }

    TEST(RootError, PerSidePreservesNonuniformRows)
    {
        std::unique_ptr<Diagram> root(fork_node(row(1, 0), row(1, 0)));
        EXPECT_EQ(rank(*root, 1).front().upper_sq, 1);
        EXPECT_EQ(rank(*root, 1, {.by_side = true}).front().upper_sq, 0);
        check_scores(*root, 1, true);
    }

    TEST(RootError, LocalHeuristicHasUnboundedRatio)
    {
        for (int m : {2, 1000})
        {
            auto *a = row(1, 1);
            a->lefto(Diagram::eig0(0), -1);
            a->righto(Diagram::eig0(0), -1);
            Diagram root(2);
            root.lefto(a, m);
            auto *b = row(1, 1), *c = row(4, 4);
            root.lefto(c, 0.125);
            root.righto(b, 0.5);
            for (const auto &entry : root.evaluate())
                EXPECT_EQ(entry, 0.5);

            // Compare individual choices before the small-register repacker.
            EXPECT_EQ(selection::get_mergees_at_height(1, &root, selection::MIN_IMPRECISION),
                      (selection::Mergees{a, b}));
            EXPECT_EQ(selection::get_mergees_at_height(1, &root, selection::MIN_ROOT_BOUND),
                      (selection::Mergees{b, c}));
            check_scores(root, 1, false);
            auto scores = rank(root, 1, unlimited);
            ASSERT_EQ(scores.size(), 3);
            EXPECT_EQ(scores[0].groups, (Groups{{1, 2}}));
            EXPECT_EQ(scores[0].upper_sq, 2.25);
            EXPECT_EQ(scores[1].groups, (Groups{{0, 2}}));
            EXPECT_EQ(scores[1].upper_sq, m * m);
            EXPECT_EQ(scores[2].upper_sq, 16 * m * m);
            pair_bounds(root, 1,
                        [](size_t i, size_t j, double bound)
                        {
                            if (i == 1 && j == 2)
                                EXPECT_EQ(bound, 2.25);
                        });
        }
    }

    // Factor the common normalization out of the graph so 1/50 and 1/30
    // never round to binary64. Squared errors scale by its square.
    std::unique_ptr<Diagram> four_prefixes(int a, int b, int c, int d)
    {
        return std::unique_ptr<Diagram>(
            fork_node(fork_node(row(a, a), row(b, b)), fork_node(row(c, c), row(d, d))));
    }

    TEST(RootError, GreedyCanMissBestPartition)
    {
        auto root = four_prefixes(-24, -7, 7, 24);
        auto pairs = rank(*root, 1, unlimited);
        EXPECT_EQ(pairs.front().groups, (Groups{{1, 2}}));
        auto first = reduction::apply_groups(*root, 1, pairs.front().groups);
        EXPECT_EQ(first->count_nodes_at_height(1), 3);
        auto second = rank(*first, 1, {.max_splits = std::nullopt, .reference = root.get()});
        EXPECT_EQ(second.front().upper_sq, 31 * 31);
        auto partitions = rank(*root, 1, unlimited, 2);
        EXPECT_EQ(partitions.size(), 7);
        EXPECT_EQ(partitions.front().groups, (Groups{{0, 1}, {2, 3}}));
        EXPECT_EQ(partitions.front().upper_sq, 17 * 17);
    }

    TEST(RootError, PartitionsMatchEveryTwoStepSequenceWithAdditiveParents)
    {
        Diagram root(2);
        auto *a = row(-1, ampl::Amplitude(1, 2));
        root.lefto(a);
        root.lefto(row(1, 0), -1);
        root.lefto(row(ampl::Amplitude(-1, 2), 1), ampl::Amplitude(2, -1));
        root.righto(a, -1);
        root.righto(row(0, 1));
        const auto old = root.evaluate();
        for (bool by_side : {false, true})
        {
            const Options options{.max_splits = std::nullopt, .by_side = by_side};
            auto image = [](const diagram::Evaluation &values)
            {
                std::vector<std::array<double, 4>> result;
                for (const auto &x : values)
                    result.push_back({x.min_real(), x.max_real(), x.min_imag(), x.max_imag()});
                return result;
            };
            std::set<decltype(image(old))> direct, sequential;
            for (const auto &s : rank(root, 1, options, 2))
            {
                auto values = reduction::apply_groups(root, 1, s.groups, by_side)->evaluate();
                direct.insert(image(values));
                double worst = 0;
                for (size_t i = 0; i < old.size(); ++i)
                    worst = std::max(worst, distance_sq(old[i], values[i], false));
                EXPECT_EQ(s.upper_sq, worst);
            }
            for (const auto &first : rank(root, 1, options))
            {
                auto step = reduction::apply_groups(root, 1, first.groups, by_side);
                for (const auto &second : rank(*step, 1, options))
                    sequential.insert(
                        image(reduction::apply_groups(*step, 1, second.groups, by_side)->evaluate()));
            }
            EXPECT_EQ(direct, sequential);
        }
    }

    TEST(RootError, FutureGateChangesBestPair)
    {
        auto root = four_prefixes(-13, -7, 6, 14);
        Matrix gate(3);
        for (size_t i = 0; i < 8; ++i)
            gate(i, i) = 1;
        for (size_t i : {0, 1})
        {
            gate(i, i) = 0.6;
            gate(i, i + 2) = gate(i + 2, i) = 0.8;
            gate(i + 2, i + 2) = -0.6;
        }
        const auto scores = rank(*root, 1, unlimited);
        EXPECT_EQ(scores.front().groups, (Groups{{0, 1}}));
        std::vector<std::pair<double, Groups>> final;
        for (const auto &s : scores)
        {
            auto result = reduction::apply_groups(*root, 1, s.groups);
            final.emplace_back(final_error_sq(*root, *result, gate), s.groups);
        }
        EXPECT_DOUBLE_EQ(final.front().first, 42. * 42 / 25);
        auto best = std::min_element(final.begin(), final.end());
        EXPECT_EQ(best->first, 64);
        EXPECT_EQ(best->second, (Groups{{2, 3}}));
    }

    TEST(RootError, FinalWideningThroughComplexRotation)
    {
        std::unique_ptr<Diagram> a(row(Interval(-1, -2, 1, 2), 0)), b(row(Interval(-2, -2, 2, 2), 0));
        Matrix gate(1);
        gate(0, 0) = {0.6, 0.8};
        gate(1, 1) = 1;
        EXPECT_DOUBLE_EQ(final_error_sq(*a, *b, gate, true), 1);
        EXPECT_DOUBLE_EQ(final_error_sq(*a, *b, gate), 25 + 4.8 * 4.8);
        EXPECT_THROW(final_error_sq(*b, *a, gate, true), std::invalid_argument);
        EXPECT_THROW(final_error_sq(*a, *b, Matrix(2)), std::invalid_argument);
    }

    // Assignment bits select paths to a cancelling row. With the threshold
    // gadget, multiply the whole root by three to keep every weight dyadic.
    std::unique_ptr<Diagram> cut_instance(size_t n, const std::vector<std::pair<size_t, size_t>> &edges,
                                          std::optional<int> threshold = {})
    {
        auto root = std::make_unique<Diagram>(n + 2);
        auto *zero = row(1, 0);
        zero->lefto(Diagram::eig0(0), -1);
        auto path = [](Diagram *tail, const std::string &pattern)
        {
            for (auto bit = pattern.rbegin(); bit != pattern.rend(); ++bit)
            {
                auto *parent = new Diagram(tail->height + 1);
                if (*bit != '1')
                    parent->lefto(tail);
                if (*bit != '0')
                    parent->righto(tail);
                tail = parent;
            }
            return tail;
        };
        for (auto [i, j] : edges)
            for (char bit : {'0', '1'})
            {
                std::string pattern(n, '?');
                pattern[i] = bit;
                pattern[j] = bit == '0' ? '1' : '0';
                root->lefto(path(zero, pattern), threshold ? 3 : 1);
            }
        const std::string empty(n, '0');
        if (!threshold)
            root->righto(path(row(1, 0), empty));
        else
        {
            auto *b = row(1, 1);
            double t = 2 * *threshold - 1;
            root->righto(path(b, empty), t);
            root->righto(path(row(2, 2), empty), -t / 2);
            for (size_t i : {0, 1})
            {
                auto word = empty;
                word[i] = '1';
                root->righto(path(b, word), 1.5);
            }
        }
        return root;
    }

    TEST(RootError, CutBoundConvergesToWitness)
    {
        auto graph = cut_instance(3, {{0, 1}, {0, 2}, {1, 2}});
        auto prev = rank(*graph, 1).front();
        EXPECT_EQ(prev.upper_sq, 36);
        for (std::optional<size_t> limit : std::array<std::optional<size_t>, 4>{1, 3, 8, std::nullopt})
        {
            auto cur = rank(*graph, 1, {.max_splits = limit}).front();
            EXPECT_LE(prev.lower_sq, cur.lower_sq);
            EXPECT_LE(cur.upper_sq, prev.upper_sq);
            prev = cur;
        }
        EXPECT_EQ(prev.upper_sq, 4);
        EXPECT_EQ(prev.lower_sq, 4);
    }

    TEST(RootError, BestPairDecidesMaxCut)
    {
        for (size_t last : {0, 3})
        {
            auto graph = cut_instance(4, {{0, 1}, {1, 2}, {2, last}}, 3);
            int k = last == 0 ? 2 : 3;
            for (bool by_side : {false, true})
            {
                Options options{.max_splits = std::nullopt, .by_side = by_side};
                auto choices = rank(*graph, 1, options);
                std::map<Groups, double> costs;
                for (const auto &s : choices)
                    costs[s.groups] = s.upper_sq / 9;
                EXPECT_EQ(costs.at({{0, 1}}), k * k);
                EXPECT_EQ(costs.at({{0, 2}}), 4 * k * k);
                EXPECT_EQ(costs.at({{1, 2}}), 6.25);
                EXPECT_EQ((choices.front().groups == Groups{{1, 2}}), k >= 3);
                auto chosen = score(*graph, 1, choices.front().groups, options);
                EXPECT_EQ(chosen.upper_sq, choices.front().upper_sq);
                EXPECT_EQ(chosen.witness, choices.front().witness);
            }
        }
    }

    TEST(RootError, LongSharedChainNeedsNoSplits)
    {
        auto *tail = fork_node(row(1, 1), row(2, 2));
        for (size_t h = 3; h <= 127; ++h)
            tail = fork_node(tail, tail);
        std::unique_ptr<Diagram> root(tail);
        auto best = rank(*root, 1, unlimited).front();
        EXPECT_EQ(best.lower_sq, 1);
        EXPECT_EQ(best.upper_sq, 1);
        EXPECT_EQ(best.splits, 0);
        EXPECT_EQ(best.witness.size(), 127);
    }

    TEST(RootError, ScoringUsesSimulatorPrecision)
    {
        Diagram root(2);
        auto *x = row(1, 1);
        const double tiny = std::ldexp(1., -80);
        x->lefto(Diagram::eig0(0), tiny);
        x->righto(Diagram::eig0(0), tiny);
        root.lefto(x);
        root.righto(row(1, 1));
        EXPECT_EQ(root.evaluate()[0], Interval(1));
        EXPECT_EQ(rank(root, 1, unlimited).front().upper_sq, 0);
        check_scores(root, 1, false);
    }

    TEST(RootError, RejectOverflowBeforeRanking)
    {
        Diagram root(2);
        root.lefto(row(1, 1), 1e200);
        root.righto(row(2, 2));
        EXPECT_THROW(rank(root, 1), std::overflow_error);
        EXPECT_THROW(selection::get_mergees_at_height(1, &root, selection::MIN_ROOT_BOUND),
                     std::overflow_error);
    }

    TEST(RootError, RejectInvalidInputs)
    {
        auto root = four_prefixes(-24, -7, 7, 24);
        EXPECT_THROW(rank(*root, 0), std::invalid_argument);
        EXPECT_THROW(rank(*root, 1, {}, 4), std::invalid_argument);
        EXPECT_THROW(reduction::apply_groups(*root, 1, {{0, 1}, {1, 2}}), std::invalid_argument);
        EXPECT_THROW(score(*root, 1, {{0, 4}}), std::invalid_argument);
        EXPECT_THROW(score(*root, 1, {{0}}), std::invalid_argument);
        Diagram other(2);
        EXPECT_THROW(rank(*root, 1, {.reference = &other}), std::invalid_argument);
        root->left.front().x = std::numeric_limits<double>::infinity();
        EXPECT_THROW(rank(*root, 1), std::invalid_argument);
    }
}
