/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.KarpMiller
import PetriNets.CoveringGraph.Completeness

/-!
# Completeness of the Karp–Miller construction

Provides completeness proof of the Karp–Miller tree. Every reachable
concrete marking is covered by a tree label.
The marking equivalence between the Karp–Miller tree and the coveringLTS
ensures that every reachable marking is represented in the tree.
Therefore, the covering LTS completeness carries over to the Karp–Miller tree.
-/

@[expose] public section

namespace PetriNet.KarpMiller

variable {P T : Type*}
variable [FinEnum P] [FinEnum T]
variable (net : WeightedNet P T)

/-- **Karp–Miller over-approximation for reachability.**

For every marking `tgt` reachable from `m₀`, there exists an ω-marking `mω` occurring in the
finite Karp–Miller tree such that `tgt ≤ mω`.
Completeness of the covering LTS ensures that there exists a covering marking, and the marking equivalence guarantees that it appears in the Karp–Miller tree.
 -/
theorem karpMillerDFS_covers_of_reachable
    {m₀ tgt : Marking P}
    (hreach : net.Reachable m₀ tgt) :
    ∃ mω,
      (karpMillerDFS net (Branch.root m₀)).HasNode mω ∧
      tgt ≤ mω := by
  -- get a reachable coveringLTS node that covers the reachable marking `tgt`
  obtain ⟨node, hreachable, hcover⟩ := CoveringGraph.coveringLTS_covers_of_reachable net hreach
  refine ⟨node.marking, ?_, hcover⟩
  -- the node marking appears in the Karp–Miller tree because it is in the coveringLTS
  apply (karpMillerDFS_hasNode_iff_exists_coveringLTS_canReach net m₀ node.marking).mpr
  use node


end PetriNet.KarpMiller
