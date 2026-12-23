#pragma once

#include <diagram.h>
#include <memory>
#include <optional>
#include <string_view>

/// Computational-basis measurement on Cartesian additive graphs. Patterns are
/// most-significant bit first, one '0', '1' or '?' per level. Real intervals
/// give the lower endpoint first. See doc/MEASUREMENT.md.
namespace measurement
{
    /// Squared norm of the matching amplitudes. No normalization assumption.
    absi::RealInterval mass(const diagram::Diagram &d, std::string_view pattern);

    /// Euclidean distance between vectors chosen independently in two graphs.
    /// The upper bound can charge the error of one compression step.
    absi::RealInterval l2_distance(const diagram::Diagram &a, const diagram::Diagram &b);

    /// For unit vectors within l2_error of some vector in the evaluated boxes.
    /// Returns nullopt if the two mass ranges miss normalization by more than 1e-14.
    std::optional<absi::RealInterval> probability(const diagram::Diagram &d, std::string_view pattern,
                                                  ampl::Real l2_error = 0);

    /// Keep all qubits and zero the nonmatching coordinates. The result is
    /// independently owned and preserves sharing among the surviving edges.
    std::unique_ptr<diagram::Diagram> project(const diagram::Diagram &d, std::string_view pattern);

    enum class Input
    {
        Arbitrary,
        Normalized
    };

    struct Selection
    {
        absi::RealInterval mass;
        /// Empty if the lower bound is zero. Then upper == 0 rules the outcome
        /// out, while upper > 0 leaves positivity unresolved.
        std::unique_ptr<diagram::Diagram> state;
    };

    /// Enclose the projected state divided by its norm. Normalized uses the
    /// complementary event too and throws domain_error for inconsistent bounds.
    Selection postselect(const diagram::Diagram &d, std::string_view pattern, Input input = Input::Arbitrary);
} // namespace measurement
