#include <gateappliers.h>
#include <measurement.h>
#include <reduction.h>

#include <gtest/gtest.h>
#include <algorithm>
#include <cfenv>

namespace
{
    using diagram::Diagram;
    using measurement::Bounds;
    using measurement::Input;

    void expect_bounds(Bounds bounds, double lo, double hi)
    {
        EXPECT_EQ(bounds.lower, lo);
        EXPECT_EQ(bounds.upper, hi);
    }

    bool matches(std::string_view mask, size_t index)
    {
        for (auto it = mask.rbegin(); it != mask.rend(); ++it, index >>= 1)
            if (*it != '?' && *it != '0' + (index & 1))
                return false;
        return true;
    }

    std::vector<std::string> patterns(size_t n)
    {
        if (n == 0)
            return {""};
        std::vector<std::string> result;
        for (const auto &suffix : patterns(n - 1))
            for (char bit : {'0', '1', '?'})
                result.push_back(bit + suffix);
        return result;
    }

    // Exact range on the independent Cartesian product for small dyadic boxes.
    Bounds dense_mass(const diagram::Evaluation &v, std::string_view mask, bool select)
    {
        Bounds result{};
        for (size_t j = 0; j < v.size(); ++j)
        {
            if (matches(mask, j) != select)
                continue;
            auto add = [&](double lo, double hi)
            {
                const double nearest = std::clamp(0., lo, hi);
                result.lower += nearest * nearest;
                result.upper += std::max(lo * lo, hi * hi);
            };
            add(v[j].min_real(), v[j].max_real());
            add(v[j].min_imag(), v[j].max_imag());
        }
        return result;
    }

    // Repeated edges, complex phases and two references to one additive child.
    std::unique_ptr<Diagram> additive(bool widen)
    {
        auto *leaf = Diagram::eig0(0);
        auto *u = new Diagram(1);
        auto *v = new Diagram(1);
        u->lefto(leaf, widen ? Interval(.25, -.25, .75, .25) : Interval(.5));
        u->righto(leaf, ampl::Amplitude(.25, -.5));
        v->lefto(leaf, -ampl::i);
        v->righto(leaf, widen ? Interval(-1., -.5, .5, 0.) : Interval(-.25));
        auto *a = new Diagram(2);
        auto *b = new Diagram(2);
        a->lefto(u, -ampl::i);
        a->lefto(v, ampl::Amplitude(.25, .5));
        a->righto(v, -.5);
        a->righto(v, .25);
        b->lefto(v, widen ? Interval(-.5, 0., .5, .5) : Interval(ampl::Amplitude(0., .25)));
        b->righto(u, .5);
        auto root = std::make_unique<Diagram>(3);
        root->lefto(a, .5);
        root->lefto(b, ampl::i);
        root->righto(b, -.5);
        root->righto(a, ampl::Amplitude(.25, -.25));
        return root;
    }

    TEST(Measurement, AllPartialPatternsAgainstDenseVector)
    {
        const auto d = additive(false);
        const auto v = d->evaluate();
        for (const auto &pattern : patterns(3))
        {
            SCOPED_TRACE(pattern);
            const auto dense = dense_mass(v, pattern, true);
            expect_bounds(measurement::mass(*d, pattern), dense.lower, dense.upper);
            const auto projection = measurement::project(*d, pattern)->evaluate();
            const auto selection = measurement::postselect(*d, pattern);
            ASSERT_GT(dense.lower, 0.);
            ASSERT_NE(selection.state, nullptr);
            const auto state = selection.state->evaluate();
            for (size_t j = 0; j < v.size(); ++j)
            {
                EXPECT_EQ(projection[j], matches(pattern, j) ? v[j] : absi::zero);
                const auto expected = projection[j] * (1. / std::sqrt(dense.lower));
                EXPECT_NEAR(state[j].min_real(), expected.min_real(), 1e-14);
                EXPECT_NEAR(state[j].max_real(), expected.max_real(), 1e-14);
                EXPECT_NEAR(state[j].min_imag(), expected.min_imag(), 1e-14);
                EXPECT_NEAR(state[j].max_imag(), expected.max_imag(), 1e-14);
            }
        }
    }

    TEST(Measurement, EveryCoordinateChoiceAfterWidening)
    {
        const auto d = additive(true);
        const auto v = d->evaluate();
        for (const auto &pattern : patterns(3))
        {
            SCOPED_TRACE(pattern);
            const auto selected = dense_mass(v, pattern, true);
            const auto rejected = dense_mass(v, pattern, false);
            const auto bounds = measurement::mass(*d, pattern);
            EXPECT_GE(bounds.lower, 0.);
            EXPECT_LE(bounds.lower, selected.lower);
            EXPECT_GE(bounds.upper, selected.upper);
            if (pattern.find('?') == std::string::npos)
                expect_bounds(bounds, selected.lower, selected.upper);

            const auto lo = std::max(selected.lower, 1 - rejected.upper);
            const auto hi = std::min(selected.upper, 1 - rejected.lower);
            if (lo <= hi)
            {
                const auto probability = measurement::probability(*d, pattern);
                ASSERT_TRUE(probability);
                EXPECT_LE(probability->lower, lo);
                EXPECT_GE(probability->upper, hi);
            }

            const auto projection = measurement::project(*d, pattern)->evaluate();
            for (size_t j = 0; j < v.size(); ++j)
                EXPECT_EQ(projection[j], matches(pattern, j) ? v[j] : absi::zero);
        }
    }

    TEST(Measurement, PartialMeasurementPreservesRelativePhase)
    {
        // (|000> - |010> + |100> - |110>)/2.
        auto *suffix = Diagram::eig0(1);
        auto *pair = new Diagram(2);
        pair->lefto(suffix, .5);
        pair->righto(suffix, -.5);
        Diagram d(3);
        d.lefto(pair);
        d.righto(pair);
        const auto v = d.evaluate();
        for (const auto &pattern : patterns(3))
        {
            SCOPED_TRACE(pattern);
            const auto dense = dense_mass(v, pattern, true);
            const auto p = measurement::probability(d, pattern);
            ASSERT_TRUE(p);
            expect_bounds(*p, dense.lower, dense.upper);
        }

        const auto chosen = measurement::postselect(d, "1?0", Input::Normalized);
        expect_bounds(chosen.mass, .5, .5);
        ASSERT_NE(chosen.state, nullptr);
        // The middle qubit remains |->. A Hadamard maps it to |1>.
        gateappliers::apply_h(chosen.state.get(), 1);
        expect_bounds(measurement::mass(*chosen.state, "100"), 0., 0.);
        const auto one = measurement::mass(*chosen.state, "110");
        EXPECT_NEAR(one.lower, 1., 1e-14);
        EXPECT_NEAR(one.upper, 1., 1e-14);
    }

    TEST(Measurement, RawMassSkipsRejectedPrefixes)
    {
        auto *suffix = Diagram::eig0(1);
        auto *middle = new Diagram(2);
        middle->lefto(suffix, .5);
        middle->righto(suffix, std::numeric_limits<double>::max());
        Diagram d(3);
        d.lefto(middle);
        d.righto(middle);
        expect_bounds(measurement::mass(d, "?0?"), .5, .5);
        EXPECT_NE(measurement::postselect(d, "?0?").state, nullptr);
        EXPECT_THROW(measurement::mass(d, "???"), std::overflow_error);
    }

    TEST(Measurement, InterferenceAndParallelEdges)
    {
        Diagram d(2);
        auto *suffix = Diagram::eig0(1);
        d.lefto(suffix, ampl::i);
        d.lefto(suffix, -ampl::i);
        d.righto(suffix, .5);
        d.righto(suffix, .5);
        expect_bounds(measurement::mass(d, "0?"), 0, 0);
        expect_bounds(measurement::mass(d, "1?"), 1, 1);
        auto no = measurement::postselect(d, "0?", Input::Normalized);
        EXPECT_EQ(no.state, nullptr);
        EXPECT_EQ(no.mass.upper, 0);
        auto yes = measurement::postselect(d, "1?", Input::Normalized);
        ASSERT_NE(yes.state, nullptr);
        EXPECT_EQ(yes.state->evaluate()[2], absi::one);
    }

    TEST(Measurement, SharedWitnessCannotBeAssumedAfterWidening)
    {
        auto *suffix = new Diagram(1);
        suffix->lefto(Diagram::eig0(0), Interval(-.5, 0, .5, 0));
        Diagram d(2);
        d.lefto(suffix, 1.);
        d.lefto(suffix, -1.);
        d.righto(suffix, 1.);
        d.righto(suffix, 1.);
        // One assignment always cancels on the left. Independent evaluated
        // boxes permit either |00> or |10>, even with normalization.
        for (auto pattern : {"0?", "1?"})
        {
            const auto selected = measurement::postselect(d, pattern, Input::Normalized);
            expect_bounds(selected.mass, 0, 1);
            EXPECT_EQ(selected.state, nullptr);
        }
    }

    TEST(Measurement, CartesianHullOfARotationAddsCorners)
    {
        auto *suffix = new Diagram(1);
        suffix->lefto(Diagram::eig0(0), absi::unit_box);
        Diagram d(2);
        d.lefto(suffix, ampl::Amplitude(.5, .5));
        // The largest squared modulus of a product is 1. Its Cartesian
        // hull includes 1+i, so the abstract mass must also allow 2.
        expect_bounds(measurement::mass(d, "00"), 0, 2);
        const auto bounds = measurement::mass(d, "0?");
        EXPECT_EQ(bounds.lower, 0);
        EXPECT_GE(bounds.upper, 2);
    }

    TEST(Measurement, APositiveMarginalSurvivesIntervalWidening)
    {
        auto *suffix = new Diagram(1);
        suffix->lefto(Diagram::eig0(0), Interval(.5, 0, .625, 0));
        suffix->righto(Diagram::eig0(0), Interval(-.625, 0, -.5, 0));
        Diagram d(2);
        d.lefto(suffix, ampl::i);
        d.righto(suffix, .5);
        const auto selection = measurement::postselect(d, "0?");
        ASSERT_NE(selection.state, nullptr);
        const auto dense = dense_mass(d.evaluate(), "0?", true);
        EXPECT_LE(selection.mass.lower, dense.lower);
        EXPECT_GE(selection.mass.upper, dense.upper);
        EXPECT_NEAR(selection.mass.lower, dense.lower, 1e-14);
        EXPECT_NEAR(selection.mass.upper, dense.upper, 1e-14);
        const auto state = selection.state->evaluate();
        for (auto x : {.5, .625})
            for (auto y : {-.5, -.625})
            {
                EXPECT_TRUE(state[0].contains(ampl::i * (x / std::hypot(x, y))));
                EXPECT_TRUE(state[1].contains(ampl::i * (y / std::hypot(x, y))));
            }
    }

    TEST(Measurement, ComplementTightensAndCanProvePositivity)
    {
        Diagram d(1);
        d.lefto(Diagram::eig0(0), Interval(0, 0, 2, 0));
        const auto raw = measurement::postselect(d, "0");
        expect_bounds(raw.mass, 0, 4);
        EXPECT_EQ(raw.state, nullptr);
        const auto physical = measurement::postselect(d, "0", Input::Normalized);
        expect_bounds(physical.mass, 1, 1);
        ASSERT_NE(physical.state, nullptr);
        EXPECT_TRUE(physical.state->evaluate()[0].contains(1.));
        d.righto(Diagram::eig0(0), .5);
        auto p = measurement::probability(d, "0");
        ASSERT_TRUE(p);
        expect_bounds(*p, .75, .75);
    }

    TEST(Measurement, ConditionalStateWithAnUncertainDenominator)
    {
        Diagram d(2);
        auto *suffix = Diagram::eig0(1);
        d.lefto(suffix, Interval(-1, .5, -.5, 1));
        d.righto(suffix, 2.);
        const auto selection = measurement::postselect(d, "00");
        expect_bounds(selection.mass, .5, 2);
        ASSERT_NE(selection.state, nullptr);
        const auto normalized = selection.state->evaluate();
        for (const auto x : {-.5, -.75, -1.})
            for (const auto y : {.5, .75, 1.})
            {
                const ampl::Amplitude z(x, y);
                EXPECT_TRUE(normalized[0].contains(z / std::abs(z)));
            }
        EXPECT_EQ(normalized[2], absi::zero);
    }

    TEST(Measurement, FinalErrorAndInconsistentNormalization)
    {
        Diagram d(1);
        d.lefto(Diagram::eig0(0), .75);
        expect_bounds(measurement::mass(d, "0"), .5625, .5625);
        EXPECT_FALSE(measurement::probability(d, "0"));
        EXPECT_THROW(measurement::postselect(d, "0", Input::Normalized), std::domain_error);
        auto p = measurement::probability(d, "1", .25);
        ASSERT_TRUE(p);
        expect_bounds(*p, 0, .0625);
        p = measurement::probability(d, "?", .25);
        ASSERT_TRUE(p);
        expect_bounds(*p, 1, 1);
    }

    TEST(Measurement, CompressionDistanceIncludesInterference)
    {
        const auto d = additive(false);
        const auto truncated = measurement::project(*d, "1??");
        const auto distance = measurement::l2_distance(*d, *truncated);
        const auto expected = std::sqrt(dense_mass(d->evaluate(), "0??", true).lower);
        EXPECT_LE(distance.lower, expected);
        EXPECT_GE(distance.upper, expected);
        EXPECT_NEAR(distance.upper, expected, 1e-14);
        expect_bounds(measurement::l2_distance(*d, *d), 0, 0);

        Diagram initial(1);
        initial.lefto(Diagram::eig0(0));
        Diagram approximate(1);
        approximate.lefto(Diagram::eig0(0), Interval(.75, 0, .875, 0));
        auto error = measurement::l2_distance(initial, approximate);
        expect_bounds(error, .125, .25);
        const auto p = measurement::probability(approximate, "0", error.upper);
        ASSERT_TRUE(p);
        EXPECT_EQ(p->upper, 1);
        EXPECT_THROW(measurement::l2_distance(initial, *d), std::invalid_argument);
    }

    TEST(Measurement, BellAndNormalizedFallback)
    {
        std::unique_ptr<Diagram> d(Diagram::eig0(2));
        gateappliers::apply_h(d.get(), 0);
        gateappliers::apply_cx(d.get(), 0, 1);
        for (auto pattern : {"0?", "1?", "?0", "?1", "00", "11"})
        {
            auto p = measurement::probability(*d, pattern, 1e-14);
            ASSERT_TRUE(p);
            EXPECT_LE(p->lower, .5);
            EXPECT_GE(p->upper, .5);
            EXPECT_NEAR(p->lower, .5, 1e-13);
            EXPECT_NEAR(p->upper, .5, 1e-13);
        }
        const auto chosen = measurement::postselect(*d, "?1");
        ASSERT_NE(chosen.state, nullptr);
        EXPECT_TRUE(chosen.state->evaluate()[3].contains(1.));
        reduction::enclose_normalized_state(d.get());
        const auto uncertain = measurement::postselect(*d, "?1", Input::Normalized);
        EXPECT_EQ(uncertain.state, nullptr);
        expect_bounds(uncertain.mass, 0, 1);
    }

    TEST(Measurement, ProjectionKeepsSharingWithoutAliasingTheSource)
    {
        auto d = additive(false);
        auto graph = measurement::project(*d, "??1");
        EXPECT_NE(graph->left[0].d, d->left[0].d);
        EXPECT_EQ(graph->left[0].d, graph->right[1].d);
        EXPECT_EQ(graph->left[1].d, graph->right[0].d);
        d.reset();
        EXPECT_EQ(graph->count_nodes_at_height(1), 2);
        gateappliers::apply_x(graph.get(), 2);
        expect_bounds(measurement::mass(*graph, "??1"), 0, 0);
    }

    TEST(Measurement, WideRegisterWithoutStateVector)
    {
        const size_t n = 128;
        auto *child = Diagram::eig0(0);
        for (size_t height = 1; height <= n; ++height)
        {
            auto *node = new Diagram(height);
            node->lefto(child, ampl::Amplitude(.5, .5));
            node->righto(child, ampl::Amplitude(.5, -.5));
            child = node;
        }
        std::unique_ptr<Diagram> d(child);
        std::string pattern(n, '?');
        pattern[0] = '1';
        pattern[43] = '0';
        pattern[n - 1] = '1';
        auto selection = measurement::postselect(*d, pattern, Input::Normalized);
        expect_bounds(selection.mass, .125, .125);
        ASSERT_NE(selection.state, nullptr);
        EXPECT_EQ(selection.state->count_nodes_at_height(1), 1);
        expect_bounds(measurement::mass(*d, std::string(n, '1')), std::ldexp(1., -128),
                      std::ldexp(1., -128));
    }

    TEST(Measurement, TerminalAndInvalidInputs)
    {
        Diagram leaf(0);
        auto selection = measurement::postselect(leaf, "", Input::Normalized);
        expect_bounds(selection.mass, 1, 1);
        ASSERT_NE(selection.state, nullptr);
        EXPECT_NE(selection.state.get(), Diagram::eig0(0));
        expect_bounds(measurement::mass(*selection.state, ""), 1, 1);
        Diagram d(1);
        EXPECT_THROW(measurement::mass(d, ""), std::invalid_argument);
        EXPECT_THROW(measurement::project(d, "x"), std::invalid_argument);
        EXPECT_THROW(measurement::probability(d, "?", -1), std::invalid_argument);
        EXPECT_THROW(measurement::postselect(d, "??"), std::invalid_argument);
        d.lefto(Diagram::eig0(0), Interval(1., 0., -1., 0.));
        EXPECT_THROW(measurement::mass(d, "0"), std::invalid_argument);
    }

    TEST(Measurement, NumericalLimitsAndRoundingRestoration)
    {
        Diagram d(1);
        d.lefto(Diagram::eig0(0), .1);
        const auto before = std::fegetround();
        ASSERT_EQ(std::fesetround(FE_DOWNWARD), 0);
        const auto p = measurement::mass(d, "0");
        EXPECT_EQ(std::fegetround(), FE_DOWNWARD);
        const long double exact = static_cast<long double>(.1) * .1;
        EXPECT_LT(p.lower, exact);
        EXPECT_GT(p.upper, exact);
        d.righto(Diagram::eig0(0), std::numeric_limits<double>::max());
        EXPECT_THROW(measurement::mass(d, "1"), std::overflow_error);
        EXPECT_EQ(std::fegetround(), FE_DOWNWARD);
        EXPECT_EQ(std::fesetround(before), 0);
        Diagram tiny(1);
        tiny.lefto(Diagram::eig0(0), std::numeric_limits<double>::min());
        const auto small = measurement::postselect(tiny, "0");
        EXPECT_EQ(small.mass.lower, 0);
        EXPECT_GT(small.mass.upper, 0);
        EXPECT_EQ(small.state, nullptr);
    }
}
