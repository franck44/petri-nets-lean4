/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.KarpMiller
public import Mathlib.Data.Set.Finite.Lattice
import PetriNets.KarpMiller.Tree

/-!
# Finite sets of Karp–Miller markings

Provides a finiteness proof of the set of markings labelling a Karp–Miller tree.
-/

public section

namespace PetriNet.KarpMiller

variable {P T : Type*}

/-- The tree computed from `m₀` has finitely many distinct markings.

`collectMarkings` returns a finite list containing every marking that
labels a node in the tree.
-/
theorem karpMillerDFS_finite [FinEnum P] [FinEnum T]
    (net : WeightedNet P T) (m₀ : Marking P) :
    {m | (karpMillerDFS net (Branch.root m₀)).HasNode m}.Finite := by
  let tree := karpMillerDFS net (Branch.root m₀)
  -- collectMarkings returns a finite list of markings
  have hcollectedFinite : {m | m ∈ tree.collectMarkings}.Finite := by simp
  -- every node marking is included in the collected list
  have hsubset : {m | (tree.HasNode m)} ⊆ {m | m ∈ tree.collectMarkings} := by
    intro m hm
    -- the collected markings are exactly the markings in the tree
    exact (KarpMillerTree.mem_collectMarkings_iff m tree).mpr hm
  -- a subset of a finite set is finite
  exact hcollectedFinite.subset hsubset

end PetriNet.KarpMiller
