/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.KarpMiller.Branch

/-!
# Karp–Miller successors

Provides executable successor computations for Karp–Miller branches.

* `succBranch` accelerates the resulting marking using the branch history
  and appends it to the branch.
* `succMarkings` enumerates the enabled transitions and their unaccelerated
  successor markings.

The branch expansion rule uses these computations to extend first-occurrence
branches.
-/

@[expose] public section

namespace PetriNet

namespace KarpMiller

variable {P T : Type*}
variable {net : WeightedNet P T}

/-! ## Branch successors -/

section BranchSuccessors

variable [FinEnum P]

/-- Compute the Karp–Miller successor of `src` for transition `t`.

This function performs the firing arithmetic, accelerates the resulting
marking with respect to the history of `src`, and appends it to the branch.
The caller is responsible for ensuring that `src` is a first occurrence and `t` is
enabled. -/
def succBranch (net : WeightedNet P T) (src : Branch P) (t : T) : Branch P :=
  let m := net.omegaFiringResult src.marking t
  src ++ OmegaMarking.accelerateFinset (Branch.acceleratedPlaces m src) m

end BranchSuccessors

/-! ## Enumerating enabled firings -/

section EnabledFirings

variable [FinEnum P] [FinEnum T]

/-- Compute all the successors of a marking.

The result is a list of pairs `(t, m')` for each enabled transition at
`m`, where `m'` is the successor marking obtained by firing `t`. -/
def succMarkings (net : WeightedNet P T) (m : OmegaMarking P) :
    List (T × OmegaMarking P) :=
  let enabled := (FinEnum.toList T).filter fun t =>
    ∀ p, (net.pre p t : ℕ∞) ≤ m p
  enabled.map fun t => (t, net.omegaFiringResult m t)

/-- Every pair returned by `succMarkings` consists of an enabled transition
and its successor marking.

This is needed because we do not use OmegaEnabled in the definition of `succMarkings` itself,
so sometimes we need to explicitly relate membership in the list to enabledness and the corresponding
successor marking.

We could embed the proofs of enabledness in `succMarkings` e.g. by returning
 We could embed the proofs of enabledness in `succMarkings` e.g. by returning
 `List ({t : T // net.OmegaEnabled m t} × OmegaMarking P)` but it makes the code
more cumbersome to work with.
 -/
theorem enabled_and_eq_of_mem_succMarkings
    {m m' : OmegaMarking P} {t : T}
    (h : (t, m') ∈ succMarkings net m) :
    net.OmegaEnabled m t ∧ net.omegaFiringResult m t = m' := by
  unfold succMarkings at h
  simp only [List.mem_map] at h
  obtain ⟨_, hu, hpair⟩ := h
  obtain ⟨_, henabled⟩ := List.mem_filter.mp hu
  obtain ⟨rfl, rfl⟩ := hpair
  have hEnabled : ∀ p, (net.pre p t : ℕ∞) ≤ m p :=
    of_decide_eq_true henabled
  exact ⟨hEnabled, rfl⟩

/-- Every enabled transition and its successor marking occur in
`succMarkings`. -/
theorem mem_succMarkings_of_enabled {m : OmegaMarking P} {t : T}
    (h : net.OmegaEnabled m t) :
    (t, net.omegaFiringResult m t) ∈ succMarkings net m := by
  unfold succMarkings
  simp only [List.mem_map]
  refine ⟨t, List.mem_filter.mpr
    ⟨FinEnum.mem_toList t, decide_eq_true h⟩, rfl⟩

/-- The enumerated pairs are exactly the ω-firings from `src`. -/
theorem mem_succMarkings_iff {src tgt : OmegaMarking P} {t : T} :
    (t, tgt) ∈ succMarkings net src ↔ net.OmegaFires src t tgt := by
  constructor
  · intro h
    obtain ⟨henabled, rfl⟩ := enabled_and_eq_of_mem_succMarkings h
    exact ⟨henabled, fun _ => rfl⟩
  · intro h
    have htgt : tgt = net.omegaFiringResult src t := funext h.2
    rw [htgt]
    exact mem_succMarkings_of_enabled h.1

end EnabledFirings

end KarpMiller

end PetriNet
