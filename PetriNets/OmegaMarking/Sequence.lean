/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.CoveringGraph.Acceleration
import Mathlib.Order.WellQuasiOrder

/-!
# Increasing sequences of ω-markings

This module isolates a generic Dickson argument for infinite sequences of
`ω`-markings. It is used by the covering-graph and Karp–Miller termination
proofs.
-/

@[expose] public section

namespace PetriNet.OmegaMarking

/-- **Dickson's lemma for ω-marking sequences.** If the type of places is
finite, every infinite sequence of ω-markings `m₀, m₁, m₂, …` contains two
markings `mᵢ` and `mⱼ`, with `i < j`, such that `mᵢ ≤ mⱼ`. -/
theorem exists_le_pair {P : Type*} [Finite P]
    (markings : ℕ → OmegaMarking P) :
    ∃ i j, i < j ∧ markings i ≤ markings j := by
  exact wellQuasiOrdered_le markings

/-- A sequence of `ω`-markings whose sets of `ω`-places grow monotonically
has a suffix on which that set is constant.

Every set of `ω`-places is a subset of the finite place type. Choose a
position at which its cardinality is maximal. Every later set contains it but
cannot have greater cardinality, so the two sets are equal. -/
theorem exists_omegaPlaces_stable_from
    {P : Type*} [Fintype P]
    (markings : ℕ → OmegaMarking P)
    (hmono : ∀ {i j}, i ≤ j →
      omegaPlaces (markings i) ⊆ omegaPlaces (markings j)) :
    ∃ n₀, ∀ n, n₀ ≤ n →
      omegaPlaces (markings n) = omegaPlaces (markings n₀) := by
  classical
  -- Record only the number of ω-places at each position.
  let cardAt (n : ℕ) := (omegaPlaces (markings n)).card
  -- These cardinalities range over a finite set: none exceeds the total
  -- number of places.
  have himage : (cardAt '' (Set.univ : Set ℕ)).Finite := by
    apply (Set.finite_Iic (Finset.univ : Finset P).card).subset
    rintro k ⟨n, _, rfl⟩
    exact Finset.card_le_univ _
  -- Choose a position n₀ whose ω-place set has maximal cardinality.
  obtain ⟨n₀, _, hmax⟩ :=
    Set.Finite.exists_maximalFor' cardAt Set.univ himage Set.univ_nonempty
  -- We show that every later position has exactly the same ω-places.
  refine ⟨n₀, fun n hn ↦ ?_⟩
  -- Monotonicity gives inclusion from the set at n₀ into the set at n.
  have hsub := hmono hn
  -- Maximality of n₀ prevents the later set from having more elements.
  have hcard : cardAt n ≤ cardAt n₀ := by
    by_cases hle : cardAt n₀ ≤ cardAt n
    · exact hmax (Set.mem_univ n) hle
    · omega
  -- Inclusion and the cardinality bound force equality of the finite sets.
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

end PetriNet.OmegaMarking
