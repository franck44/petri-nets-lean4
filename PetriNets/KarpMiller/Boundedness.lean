/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.KarpMiller.Finiteness
public import PetriNets.KarpMiller.Tree
public import PetriNets.CoveringGraph.Boundedness

/-!
# Boundedness checks using the Karp–Miller tree

Provides effective (decidable) procedures for place boundedness, simultaneous
unboundedness, and finiteness of the reachable markings using the
Karp–Miller tree.

The markings in the tree are exactly those of reachable nodes in the
coveringLTS. This correspondence transfers the coveringLTS
properties to the tree. The decision procedures then scan
`collectMarkings` for marking with the property of interest.
-/

public section

namespace PetriNet

open KarpMiller

variable {P T : Type*} [FinEnum P] [FinEnum T]

/-! ## Characterisations by tree markings -/

/-- A set of places is simultaneously unbounded exactly when one Karp–Miller
tree marking has ω at every place in the set. -/
theorem WeightedNet.simultaneouslyUnboundedFrom_iff_exists_tree_marking
    (net : WeightedNet P T) (m₀ : Marking P) (A : Set P) :
    net.SimultaneouslyUnboundedFrom m₀ A ↔
      ∃ label, (karpMillerDFS net (Branch.root m₀)).HasNode label ∧
        ∀ p ∈ A, label p = ⊤ :=
  (CoveringGraph.simultaneouslyUnboundedFrom_iff_exists_omega (net := net) m₀ A).trans
    (exists_tree_marking_iff_exists_covering_node net m₀
      (fun m => ∀ p ∈ A, m p = ⊤)).symm

/-- The reachable markings are finite exactly when no tree marking contains ω. -/
theorem WeightedNet.finite_reachable_iff_no_omega_in_tree
    (net : WeightedNet P T) (m₀ : Marking P) :
    Finite {m : Marking P // net.Reachable m₀ m} ↔
      ¬ ∃ m, (karpMillerDFS net (Branch.root m₀)).HasNode m ∧ ∃ p, m p = ⊤ :=
  (CoveringGraph.finite_reachable_iff_no_omega (net := net) m₀).trans
    (exists_tree_marking_iff_exists_covering_node net m₀ (fun m => ∃ p, m p = ⊤)).not.symm

/-! ## Decision procedures -/

/-- Decide whether the places in `A` can all accumulate arbitrarily
many tokens together. Search for one tree marking with ω at every given place. -/
def WeightedNet.decidableSimultaneouslyUnboundedFrom
    (net : WeightedNet P T) (m₀ : Marking P) (A : Finset P) :
    Decidable (net.SimultaneouslyUnboundedFrom m₀ (A : Set P)) := by
  let tree := karpMillerDFS net (Branch.root m₀)
  apply decidable_of_iff
    (tree.collectMarkings.any (fun m => decide (∀ p ∈ A, m p = ⊤)) = true)
  -- equivalent to the existence of a marking in the collected markings with ω at all places in `A`
  simp only [List.any_eq_true, decide_eq_true_eq]
  -- use the property of collectMarkings
  simp only [KarpMillerTree.mem_collectMarkings_iff]
  exact (net.simultaneouslyUnboundedFrom_iff_exists_tree_marking m₀ (A : Set P)).symm

/-- Decide boundedness at `p` by checking the list of Karp–Miller node markings
for ω at that place. -/
def WeightedNet.decidablePlaceBoundedFrom
    (net : WeightedNet P T) (m₀ : Marking P) (p : P) :
    Decidable (net.PlaceBoundedFrom m₀ p) := by
  letI := net.decidableSimultaneouslyUnboundedFrom m₀ ({p} : Finset P)
  apply decidable_of_iff (¬ net.SimultaneouslyUnboundedFrom m₀ (({p} : Finset P) : Set P))
  classical
  -- reduce simultaneous unboundedness to the singleton case
  simp only [Finset.coe_singleton, WeightedNet.simultaneouslyUnboundedFrom_singleton]
  -- shift negation to BoundedFrom
  rw [← not_iff_not, not_not]
  -- unbounded iff not bounded
  apply net.placeUnboundedFrom_iff_not_placeBoundedFrom m₀ p


/-- Decide whether finitely many markings are reachable from `m₀` by
searching the Karp–Miller tree for a marking that contains ω. -/
def WeightedNet.decidableFiniteReachable
    (net : WeightedNet P T) (m₀ : Marking P) :
    Decidable (Finite {m : Marking P // net.Reachable m₀ m}) := by
  let tree := karpMillerDFS net (Branch.root m₀)
  apply decidable_of_iff
    (¬ tree.collectMarkings.any (fun m => decide (∃ p, m p = ⊤)) = true)
  -- equivalent to the non-existence of a marking with ω at `p`
  simp only [List.any_eq_true, decide_eq_true_eq]
  -- collected markings are exactly node markings in the Karp–Miller tree
  simp only [KarpMillerTree.mem_collectMarkings_iff]
  -- finite reachable markings correspond to no ω in the Karp–Miller tree
  exact (net.finite_reachable_iff_no_omega_in_tree m₀).symm

end PetriNet
