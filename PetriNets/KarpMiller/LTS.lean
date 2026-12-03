/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.KarpMiller.Successor
public import PetriNets.CoveringGraph.LTS

/-!
# Karp–Miller successor enumeration

Provides the executable successor list and its correspondence with the
covering LTS.
-/

@[expose] public section

namespace PetriNet

namespace KarpMiller

variable {P T : Type*}
variable {net : WeightedNet P T}

section FinitePlaces

variable [FinEnum P] [FinEnum T]

/-! ## Executable DFS transitions -/

/-- Compute the labelled successor branches in the Karp–Miller DFS.

If `src.marking` already occurs among `src.ancestors`, the DFS has no successors
to explore. Otherwise, for each enabled transition at `src.marking`, compute
its firing result, accelerate it using the branch history, and extend the
branch with the resulting marking. -/
def successors (net : WeightedNet P T) (src : Branch P) :
    List (T × Branch P) :=
  if src.marking ∈ src.ancestors then []
  else
    (succMarkings net src.marking).map fun candidate =>
      (candidate.1, succBranch net src candidate.1)

/-- Membership in `successors` is characterised by first-occurrence
status, enabledness, and construction of the target branch. -/
theorem mem_successors_iff {src tgt : Branch P} {t : T} :
    (t, tgt) ∈ successors net src ↔
      src.IsFirstOccurrence ∧ net.OmegaEnabled src.marking t ∧
        succBranch net src t = tgt := by
  constructor
  · intro h
    by_cases hfirst : src.marking ∈ src.ancestors
    · simp [successors, hfirst] at h
    · simp only [successors, ite_eq_right hfirst, List.mem_map] at h
      -- succBranch. Get a witness successor
      obtain ⟨pair, hsucc, hpair ⟩ := h
      -- rewrite hpair and substitute with rfl in goal
      obtain ⟨rfl , _⟩ := hpair
      -- enabledness
      have henabled := (mem_succMarkings_iff.mp hsucc).1
      exact ⟨hfirst, henabled, rfl⟩
  · rintro ⟨hfirst, henabled, rfl⟩
    -- if it is a first occurrence, it is not in its ancestors
    have hnotmem : src.marking ∉ src.ancestors := hfirst
    -- unfold definition of successors
    rw [successors]
    -- simplify the if-the-else
    rw [ite_eq_right hnotmem]
    -- if `(t, v)` is in the list, it must satisfy the property of `succMarkings`
    simp only [List.mem_map]
    -- the witness is the firing result of `t` at `src.marking`
    refine ⟨(t, net.omegaFiringResult src.marking t),
      mem_succMarkings_of_enabled henabled, ?_⟩
    simp

/-! ## Correspondence with the covering LTS -/

/-- View a branch as a covering node with the same marking and history. -/
def nodeOfBranch (branch : Branch P) : CoveringGraph.Node P :=
  ⟨branch.marking, branch.ancestors⟩

/-- View a covering node as a branch with the same marking and history. -/
def branchOfNode (node : CoveringGraph.Node P) : Branch P :=
  ⟨node.marking, node.ancestors⟩

/-- The Karp–Miller successor list enumerates exactly the covering edges
between the nodes corresponding to the source and target branches. -/
theorem mem_successors_iff_coveringLTS_tr {src tgt : Branch P} {t : T} :
    (t, tgt) ∈ successors net src ↔
      (CoveringGraph.coveringLTS net).Tr (nodeOfBranch src) t (nodeOfBranch tgt) := by
  rw [mem_successors_iff, CoveringGraph.coveringLTS_tr_iff]
  constructor
  · rintro ⟨hfirst, henabled, rfl⟩
    exact ⟨hfirst, henabled, rfl⟩
  · rintro ⟨hfirst, henabled, heq⟩
    exact ⟨hfirst, henabled, (congrArg branchOfNode heq).symm⟩

end FinitePlaces

end KarpMiller

end PetriNet
