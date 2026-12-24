#pragma once

#include <selection.h>
#include <boost/multiprecision/cpp_int.hpp>
#include <functional>
#include <optional>
#include <string>

/// Root error for a single cut. Treat the finite binary64 endpoints stored in
/// Diagram as exact rationals. Bounds exclude rounding during native reduction.
namespace root_error
{
    using diagram::Diagram;
    using selection::Groups;
    using Rational = boost::multiprecision::cpp_rational;

    /// Stream squared widening bounds in cut order, with constant work per
    /// pair after two graph passes. The visitor must leave the graph unchanged.
    using Visitor = std::function<void(size_t, size_t, const Rational &)>;
    void pair_bounds(const Diagram &root, size_t height, const Visitor &visit, bool by_side = false);

    struct Options
    {
        /// Zero gives the initial bound, nullopt requests exact search.
        std::optional<size_t> max_splits = 0;
        /// Maximize distance to the reference at the same word. With no
        /// reference, measure directed widening of the original boxes.
        const Diagram *reference = nullptr;
        bool by_side = false;
    };

    struct Score
    {
        Groups groups;
        Rational lower_sq, upper_sq;
        std::string witness; ///< A basis word attaining lower_sq, most significant bit first.
        size_t splits;
    };

    Score score(const Diagram &root, size_t height, const Groups &groups, Options options = {});

    /// Rank pairs, or partitions to the requested width, by increasing upper
    /// bound. Ties use lexicographic cut indices. Exact search can be exponential.
    std::vector<Score> rank(const Diagram &root, size_t height, Options options = {},
                            std::optional<size_t> width = std::nullopt);

    struct Point
    {
        Rational real, imag;
    };
    using Matrix = std::vector<std::vector<Point>>;

    /// For small states, propagate independent input boxes through a dense
    /// point matrix. Compute squared farthest distance, or directed widening
    /// for nested inputs. Rows are outputs, columns are input basis words.
    Rational final_error_sq(const Diagram &reference, const Diagram &result, const Matrix &matrix,
                            bool widening = false);
}
