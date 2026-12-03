/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.KarpMiller.LTS
import PetriNets.CoveringGraph.Finiteness
public import Mathlib.Data.FinEnum

/-!
# Termination of Karp–Miller DFS branches

Provides a proof that the tree of DFS recursive calls in Karp–Miller DFS is well-founded,
when the set of places and transitions are finite.

Each DFS call corresponds to a coveringLTS step with the same marking and history.
We define the DFSCalls relation to capture when one branch is a DFS call of another DFS call.
Since the coveringLTS has no infinite execution, the DFS recursive-call relation is well-founded.

-/

@[expose] public section

namespace PetriNet

namespace KarpMiller

variable {P T : Type*}

section FinitePlaces

variable [FinEnum P] [FinEnum T]

/-- `DfsCall net next current` means that `next` occurs in
`successors net current` under some transition label. The child comes
first because it is the smaller argument in the recursive-call relation,
and (Lean) `WellFounded` expects the smaller argument to come first.
We could define DfsCall with parent -> child order, provided we
adjust the usage of `WellFounded` accordingly.
-/
def DfsCall (net : WeightedNet P T)
    (next current : Branch P) : Prop :=
  ∃ t, (t, next) ∈ successors net current

/-- The recursive-call relation of the Karp–Miller DFS is well-founded.

The proof works as follows:
1. Assume there is an infinite chain of DFS calls.
2. Each call in the chain corresponds to a transition in coveringLTS.
3. This would yield an infinite execution in the covering LTS.
4. But the coveringLTS has no infinite execution, leading to a contradiction.
-/
theorem dfsCall_wellFounded (net : WeightedNet P T) : WellFounded (DfsCall net) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  -- wellfounded iff no infinite descending chain exists
  constructor
  -- Assume there is an infinite descending chain of branches
  rintro ⟨branches, hchildren⟩
  -- we want to find a contradiction
  -- we can map the chain branches to nodes in the coveringLTS
  -- define a candidate infinite execution with nodes and labels
  let nodes := fun n => nodeOfBranch (branches n)
  let labels := fun n => Classical.choose (hchildren n)
  -- We claim this is a valid execution in the coveringLTS
  apply CoveringGraph.no_OmegaExecution (net := net) (nodes := nodes) (labels := labels)
  -- we need to prove that each step defines a valid coveringLTS transition
  intro n
  -- nodes n - labels n -> nodes (n + 1) is a valid coveringLTS transition
  apply mem_successors_iff_coveringLTS_tr.mp
  exact Classical.choose_spec (hchildren n)

end FinitePlaces

end KarpMiller

end PetriNet
