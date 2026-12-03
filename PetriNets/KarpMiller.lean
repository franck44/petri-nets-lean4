/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.KarpMiller.Termination
public import PetriNets.CoveringGraph.LTS
public import Mathlib.Data.FinEnum

/-!
# The Karp–Miller construction

Provides the Karp–Miller algorithm, which builds a covering tree
for a weighted P/T net by depth-first search (DFS).
-/

@[expose] public section

namespace PetriNet

namespace KarpMiller

variable {P T : Type*}
variable {net : WeightedNet P T}

section FinitePlaces

variable [FinEnum P] [FinEnum T]

/-- A finite Karp–Miller tree. Each child node is paired with the transition used
to generate it from the marking stored at the parent node. -/
inductive KarpMillerTree (P T : Type*) where
  | node (rootMarking : OmegaMarking P)
      (children : List (T × KarpMillerTree P T))

/-- Whether the tree has a node with a given ω-marking. -/
inductive KarpMillerTree.HasNode :
    KarpMillerTree P T → OmegaMarking P → Prop where
  | root {rootMarking children} :
      HasNode (.node rootMarking children) rootMarking
  | child {rootMarking children t subtree m}
      (hchild : (t, subtree) ∈ children)
      (hnode : subtree.HasNode m) :
      HasNode (.node rootMarking children) m

/-- Construct the complete Karp–Miller tree by depth-first search, starting
from the root branch `src`. For a net with initial marking `m₀`, the initial
call is:

```lean
karpMillerDFS net (Branch.root m₀)
```

Recursive calls receive the current branch, whose ancestors record the path
from the root to its parent. This history is used internally for acceleration
and duplicate detection; only the current ω-marking of each branch is stored
in the resulting tree.

Each `child` passed to `map` is an entry from `(successors net src).attach`.
Its value `child.val` is a pair consisting of the transition label and the
successor branch. Its proof `child.property` shows that the pair belongs to
the successor list. The recursive call builds the subtree from that branch,
and the membership proof justifies the call under `dfsCall_wellFounded`.
The termination proof is erased from the compiled algorithm. -/
def karpMillerDFS (net : WeightedNet P T) (src : Branch P) :
    KarpMillerTree P T :=
  .node src.marking <| (successors net src).attach.map fun child =>
    (child.val.1, karpMillerDFS net child.val.2)
termination_by (dfsCall_wellFounded net).wrap src
decreasing_by
  exact ⟨child.val.1, child.property⟩

/-- The source marking occurs at the root of the tree constructed from its
branch. -/
theorem karpMillerDFS_hasNode_root (net : WeightedNet P T) (src : Branch P) :
    (karpMillerDFS net src).HasNode src.marking := by
  rw [karpMillerDFS]
  exact KarpMillerTree.HasNode.root

/-- A coveringLTS execution reaches a marking stored in the Karp–Miller tree.
-/
private theorem karpMillerDFS_hasNode_of_coveringMTr
    (net : WeightedNet P T) {src tgt : CoveringGraph.Node P} {labels : List T}
    (hexec : (CoveringGraph.coveringLTS net).MTr src labels tgt) :
    (karpMillerDFS net (branchOfNode src)).HasNode tgt.marking := by
  induction hexec with
  | refl => exact karpMillerDFS_hasNode_root net _
  | @stepL src t next labels tgt htr _ ih =>
      -- htr witnesses: src ──t──▶ next
      -- ih shows that the sub-tree rooted at next has a node with tgt marking
      rw [karpMillerDFS]
      -- the marking is in the subtree
      refine KarpMillerTree.HasNode.child (t := t) ?_ ih
      -- the subtree rooted at next is a child of src
      simp only [List.mem_map]
      have hmem : (t, branchOfNode next) ∈ successors net (branchOfNode src) :=
        mem_successors_iff_coveringLTS_tr.mpr htr
      exact ⟨⟨(t, branchOfNode next), hmem⟩, by simp, rfl⟩

/-- If an ω-marking `mω` occurs in the DFS tree built from `src`, then a
covering-LTS execution from `nodeOfBranch src` reaches a node with marking `mω`.
-/
private theorem exists_coveringMTr_of_karpMillerDFS_hasNode
    (net : WeightedNet P T) (src : Branch P) {mω : OmegaMarking P}
    (hnode : (karpMillerDFS net src).HasNode mω) :
    ∃ labels node,
      (CoveringGraph.coveringLTS net).MTr (nodeOfBranch src) labels node ∧
        node.marking = mω := by
  -- unfold the DFS at the root
  rw [karpMillerDFS] at hnode
  -- there are two ways to be in the tree, root or one child
  cases hnode with
  | root => exact ⟨[], nodeOfBranch src, Cslib.LTS.MTr.refl, rfl⟩
  | @child root children t subtree mω hchild hsubtree =>
      -- (t, subtree) is in the list of children of root
      simp only [List.mem_map] at hchild
      obtain ⟨srcSuccessors, _, heq⟩ := hchild
      -- recover the successor branch and its membership in the successor list
      obtain ⟨⟨_, next⟩, hnext⟩ := srcSuccessors
      simp only at heq
      -- this successor is (t, subtree)
      cases heq
      --  subtree has node with marking mω, we get a coveringLTS execution from next to that node
      -- by induction hypothesis
      obtain ⟨labels, node, hexec, hmarking⟩ :=
        exists_coveringMTr_of_karpMillerDFS_hasNode net next hsubtree
      -- get a covering step from src to next
      let srcToNextStep := mem_successors_iff_coveringLTS_tr.mp hnext
      exact ⟨t :: labels, node, hexec.stepL srcToNextStep, hmarking⟩
termination_by (dfsCall_wellFounded net).wrap src
decreasing_by exact ⟨t, hnext⟩

/-- Every marking in the Karp–Miller tree labels a reachable node in coveringLTS. -/
theorem exists_coveringLTS_canReach_of_karpMillerDFS_hasNode
    (net : WeightedNet P T) (m₀ : Marking P) (mω : OmegaMarking P)
    (h : (karpMillerDFS net (Branch.root m₀)).HasNode mω) :
    ∃ node, (CoveringGraph.coveringLTS net).CanReach
      (CoveringGraph.Node.initial m₀) node ∧ node.marking = mω := by
  obtain ⟨ts, node, hexec, hmarking⟩ :=
    exists_coveringMTr_of_karpMillerDFS_hasNode net (Branch.root m₀) h
  exact ⟨node, ⟨ts, hexec⟩, hmarking⟩

/-- Every reachable marking in coveringLTS is in the Karp–Miller tree. -/
theorem karpMillerDFS_hasNode_of_exists_coveringLTS_canReach
    (net : WeightedNet P T) (m₀ : Marking P) (mω : OmegaMarking P)
    (h : ∃ node, (CoveringGraph.coveringLTS net).CanReach
      (CoveringGraph.Node.initial m₀) node ∧ node.marking = mω) :
    (karpMillerDFS net (Branch.root m₀)).HasNode mω := by
  obtain ⟨node, ⟨ts, hexec⟩, rfl⟩ := h
  exact karpMillerDFS_hasNode_of_coveringMTr net hexec

/-- The Karp–Miller tree contains exactly the reachable ω-markings of
coveringLTS. -/
theorem karpMillerDFS_hasNode_iff_exists_coveringLTS_canReach
    (net : WeightedNet P T) (m₀ : Marking P) (mω : OmegaMarking P) :
    (karpMillerDFS net (Branch.root m₀)).HasNode mω ↔
      ∃ node, (CoveringGraph.coveringLTS net).CanReach
        (CoveringGraph.Node.initial m₀) node ∧ node.marking = mω :=
  ⟨exists_coveringLTS_canReach_of_karpMillerDFS_hasNode net m₀ mω,
    karpMillerDFS_hasNode_of_exists_coveringLTS_canReach net m₀ mω⟩

/-- A property holds for some marking in the tree built from `m₀` iff it
holds for the marking of some covering LTS node reachable from `m₀`. -/
theorem exists_tree_marking_iff_exists_covering_node
    (net : WeightedNet P T) (m₀ : Marking P) (property : OmegaMarking P → Prop) :
    (∃ m, (karpMillerDFS net (Branch.root m₀)).HasNode m ∧ property m) ↔
      ∃ node, (CoveringGraph.coveringLTS net).CanReach
        (CoveringGraph.Node.initial m₀) node ∧ property node.marking := by
  simp only [karpMillerDFS_hasNode_iff_exists_coveringLTS_canReach]
  constructor
  · rintro ⟨m, ⟨node, hreach, rfl⟩, hm⟩
    exact ⟨node, hreach, hm⟩
  · rintro ⟨node, hreach, hm⟩
    exact ⟨node.marking, ⟨node, hreach, rfl⟩, hm⟩

end FinitePlaces

end KarpMiller

end PetriNet
