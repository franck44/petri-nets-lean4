/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.KarpMiller

/-!
# Traversing Karp–Miller trees

Provides a list of the node markings and relates list membership to `HasNode`.
-/

public section

namespace PetriNet.KarpMiller

variable {P T : Type*}

/-- Collect the root marking, followed by the markings of each child subtree
in child-list order. Each node contributes one entry. -/
def KarpMillerTree.collectMarkings (tree : KarpMillerTree P T) : List (OmegaMarking P) :=
  match tree with
  | .node root children =>
    root :: children.attach.flatMap (fun child => child.val.2.collectMarkings)
-- Lean generates a sizeOf instance for inductive DT
-- The termination argument is that for each call the sizeOf tree decreases
termination_by sizeOf tree
-- sizeOf is strictly decreasing, here is the proof
decreasing_by
  -- we have to prove that each child.val.2 subtree has a smaller sizeOf
  -- get a subtree that is in children
  obtain ⟨⟨_, subtree⟩, hmem⟩ := child
  -- use the membership property to prove that the size of (t, subtree) < size of children
  have hSizeLt := List.sizeOf_lt_of_mem hmem
  -- expand SizeOf in goal
  simp
  -- expand SizeOf in hypothesis
  simp at hSizeLt
  omega

/-- A marking in the tree occurs at the root or in a child subtree. -/
private theorem KarpMillerTree.hasNode_node_iff
    {root m : OmegaMarking P} {children : List (T × KarpMillerTree P T)} :
    (KarpMillerTree.node root children).HasNode m ↔
      m = root ∨ ∃ child ∈ children, child.2.HasNode m := by
  constructor
  · intro hm
    cases hm with
    | root => exact Or.inl rfl
    | child hc hn => exact Or.inr ⟨_, hc, hn⟩
  · rintro (rfl | ⟨child, hc, hm⟩)
    · exact .root
    · exact .child hc hm

/-- A marking is in the collected list iff it labels a tree node. -/
theorem KarpMillerTree.mem_collectMarkings_iff (m : OmegaMarking P)
    (tree : KarpMillerTree P T) : m ∈ tree.collectMarkings ↔ tree.HasNode m := by
  cases tree with
  | node root children =>
    -- unfold collectMarkings for the parent node
    rw [KarpMillerTree.collectMarkings]
    -- break list into root and the children
    rw [List.mem_cons]
    -- find a child whose collected list contains m
    rw [List.mem_flatMap]
    -- express HasNode using the same root and child cases
    rw [hasNode_node_iff]
    -- clear the root case
    apply or_congr_right
    -- prove the equivalence in the child subtrees
    constructor
    · -- get a witness child whose collected list contains m
      rintro ⟨child, _, hincollect⟩
      -- use induction
      exact ⟨child.val, child.property, (mem_collectMarkings_iff m child.val.2).mp hincollect⟩
    · -- get a witness child that has a node with marking m
      rintro ⟨child, hc, hm⟩
      exact ⟨⟨child, hc⟩, List.mem_attach _ _, (mem_collectMarkings_iff m child.2).mpr hm⟩
termination_by sizeOf tree
-- prove the size decrease for both recursive calls
decreasing_by all_goals
-- try tactics in order (first one breaks .attach)
  first | have h := List.sizeOf_lt_of_mem child.property; obtain ⟨⟨_, _⟩, _⟩ := child
        | have h := List.sizeOf_lt_of_mem hc; cases child
  simp
  simp at h
  omega

end PetriNet.KarpMiller
