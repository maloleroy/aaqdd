#pragma once

#include <selection.h>
#include <powmatrix.h>
#include <functional>
#include <optional>
#include <string>

/// Root error for a single cut, in the simulator's binary64 arithmetic.
/// Bounds are estimates subject to rounding, including during search.
namespace root_error
{
    using ampl::Real;
    using diagram::Diagram;
    using selection::Groups;

    /// Stream squared widening bounds in cut order, with constant work per
    /// pair after two graph passes. The visitor must leave the graph unchanged.
    using Visitor = std::function<void(size_t, size_t, Real)>;
    void pair_bounds(const Diagram &root, size_t height, const Visitor &visit, bool by_side = false);

    struct Options
    {
        /// Zero gives the initial bound, nullopt removes the split limit.
        std::optional<size_t> max_splits = 0;
        /// Maximize distance to the reference at the same word. With no
        /// reference, measure directed widening of the original boxes.
        const Diagram *reference = nullptr;
        bool by_side = false;
    };

    struct Score
    {
        Groups groups;
        Real lower_sq, upper_sq;
        std::string witness; ///< A basis word attaining lower_sq, most significant bit first.
        size_t splits;
    };

    Score score(const Diagram &root, size_t height, const Groups &groups, Options options = {});

    /// Rank pairs, or partitions to the requested width, by increasing upper
    /// bound. Ties use lexicographic cut indices. Unlimited search can be exponential.
    std::vector<Score> rank(const Diagram &root, size_t height, Options options = {},
                            std::optional<size_t> width = std::nullopt);

    using Matrix = PowMatrix<ampl::Amplitude>;

    /// For small states, propagate independent input boxes through a dense
    /// point matrix. Compute squared farthest distance, or directed widening
    /// for nested inputs. Rows are outputs, columns are input basis words.
    Real final_error_sq(const Diagram &reference, const Diagram &result, const Matrix &matrix,
                        bool widening = false);
}
