/**
 * @file reduction.h
 * @brief Reducing abstract-interpreted additive diagrams
 */
#pragma once
#include <selection.h>
#include <memory>

/**
 * @brief A module packaging multiple reduction methods for quantum decision diagrams
 */
namespace reduction
{
    using diagram::Diagram;

    /**
     * @brief Cut dead branches from a diagram.
     *
     * @param d The quantum diagram we want to reduce.
     * @return Nothing, the reduction is performed in-place.
     */
    void cut_dead_branches(Diagram *d);

    /**
     * @brief Caps every nonterminal level of a diagram at @p max_nodes nodes.
     *
     * @param d The quantum diagram we want to reduce.
     * @param max_nodes The positive, uniform node budget.
     * @param strategy The merge-pair selection policy.
     * @return The number of widening merges. Lossless repacking returns zero.
     */
    size_t max_nodes_per_level(
        Diagram *d,
        size_t max_nodes,
        selection::MergeesChoiceStrategy strategy = selection::MIN_IMPRECISION);

    /**
     * @brief Soundly enclose an arbitrary unitary image of an abstract diagram.
     *
     * Once node merging has introduced additive uncertainty, structural gate
     * rewriting can reintroduce invalid correlations. This replaces the state
     * with a compact uniform enclosure using the unitary row-norm bound.
     */
    void enclose_unitary_image(Diagram *d, size_t gate_qubits);

    /// Replace a normalized quantum state by a uniform [-1,1] + i[-1,1] chain.
    void enclose_normalized_state(Diagram *d);

    /**
     * @brief Forces the merge of two diagrams.
     *
     * This function forces the merge of two diagrams `a` and `b` and returns the merged diagram.
     *
     * @param a The first diagram to be merged.
     * @param b The second diagram to be merged.
     * @param by_side Use separate enclosures on the left and right branches.
     * @return The merged diagram.
     */
    /// @return A heap-allocated merged node owned by the caller.
    Diagram *force_merge(const Diagram &a, const Diagram &b, bool by_side = false);

    /// Apply a partition to an independent copy using the simulator's arithmetic.
    std::unique_ptr<Diagram> apply_groups(const Diagram &root, size_t height,
                                          const selection::Groups &groups, bool by_side = false);
};
