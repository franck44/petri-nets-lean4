/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.CoveringGraph.Completeness
public import PetriNets.CoveringGraph.Soundness
public import PetriNets.MarkingGraph.Boundedness
import PetriNets.CoveringGraph.Finiteness
import PetriNets.LTS.Konig

/-!
# Unbounded places in the covering LTS

Provides characterisations of individual and simultaneous place unboundedness
by reachable ω-markings.
-/

@[expose] public section

namespace PetriNet.CoveringGraph

variable {P T : Type*} [FinEnum P]
variable {net : WeightedNet P T}


/-! ## Finiteness of reachable nodes -/

/- The set of reachable nodes in the covering LTS is finite. -/
private theorem finite_reachable_nodes [Finite T] (m₀ : Marking P) :
    Finite {node : Node P // (coveringLTS net).CanReach (Node.initial m₀) node} := by
  by_contra hinfinite
  obtain ⟨_, _, hexec, _⟩ :=
    Cslib.LTS.konig_weak (coveringLTS net) (Node.initial m₀) hinfinite
  exact no_OmegaExecution hexec

/-- The set of reachable nodes in coveringLTS is finite and
as a result all finite coordinates are in a finite set and bounded. -/
private theorem exists_bound_for_finite_coordinates [Finite T] (m₀ : Marking P) :
    ∃ B : ℕ, ∀ {node : Node P},
      (coveringLTS net).CanReach (Node.initial m₀) node →
      ∀ {p : P}, node.marking p ≠ ⊤ → node.marking p ≤ (B : ℕ∞) := by
  -- the reachable nodes
  let ReachableNode :=
    {node : Node P // (coveringLTS net).CanReach (Node.initial m₀) node}
  -- the set of reachable nodes is finite
  let _ : Finite ReachableNode := finite_reachable_nodes (net := net) m₀
  -- collect all values of finite coordinates, ω contributes zero to the range
  let value (np : ReachableNode × P) : ℕ := (np.1.val.marking np.2).toNat
  -- choose an upper bound for the natural-number values
  obtain ⟨B, hB⟩ := Finite.bddAbove_range value
  refine ⟨B, ?_⟩
  intro node hnode p hfinite
  -- the coordinate's natural-number value belongs to the range
  let coordinate : ReachableNode × P := (⟨node, hnode⟩, p)
  have hmem : (node.marking p).toNat ∈ Set.range value := ⟨coordinate, rfl⟩
  have hle : (node.marking p).toNat ≤ B := hB hmem
  -- a finite coordinate is recovered by casting its value back to ℕ∞
  rw [← ENat.natCast_toNat hfinite]
  exact ENat.natCast_le_natCast.mpr hle

/-! ## Boundedness and unboundedness in the covering LTS -/

/-- A set of places is simultaneously unbounded iff one reachable
covering-LTS node has ω at every place in the set.

The proof uses the existence of a finite upper bound `B` for all finite coordinates
and the covering properties of the LTS to establish the equivalence.

Only if:
We compute an upper bound `B` for all finite coordinates of reachable nodes.
Then take a marking `m` that has `m p > B` for all `p ∈ A`.
Use the covering property of coveringLTS to get a node with a marking `m'` that covers `m`.
If `m'` had a finite value at `p ∈ A`, it would be ` ≤ B`, contradicting the fact that `m' p > B`.

If:
We start with an arbitrary bound `B` and need to show that there is reachable
marking `m` that exceeds `B` at all places in `A`.
Get a reachable node with a marking that has ω at every place in `A`.
Any K-concretisation of this node is coverable.
So `B + 1`-concretisation of this node is coverable.
At all places in `A`, the concretised marking exceeds `B`.
 -/
theorem simultaneouslyUnboundedFrom_iff_exists_omega [Finite T]
    (m₀ : Marking P) (A : Set P) :
    net.SimultaneouslyUnboundedFrom m₀ A ↔
      ∃ node, (coveringLTS net).CanReach (Node.initial m₀) node ∧
        ∀ p ∈ A, node.marking p = ⊤ := by
  constructor
  · intro hunbounded
    classical
    -- get a finite upper bound for all finite coordinates
    obtain ⟨B, hB⟩ := exists_bound_for_finite_coordinates (net := net) m₀
    -- unfold the definition of simultaneously unboundedness, and `m`
    -- get a reachable marking `m` with `m p > B` for all `p ∈ A`
    obtain ⟨m, hreach, hlarge⟩ := hunbounded B
    -- get a reachable node covering the marking `m`
    obtain ⟨node, hnode, hcover⟩ := coveringLTS_covers_of_reachable net hreach
    -- show that node has ω at all places in `A`
    use node, hnode
    -- all places in `A` should have ω
    intro p hp
    -- assume at `p` the marking is finite
    by_contra hfinite
    -- then its value is `≤ B`
    have hleB : node.marking p ≤ B := hB hnode hfinite
    -- but `node.marking` covers `m`, so it should be at least `m p`, which is `> B`
    have hlargeOmega : (B : ℕ∞) < (m p : ℕ∞) := by exact_mod_cast hlarge p hp
    have hgtB : node.marking p > B := hlargeOmega.trans_le (hcover p)
    exact (not_le_of_gt hgtB) hleB
  · rintro ⟨node, hnode, homega⟩
    -- we have a reachable `node` with ω at all places in `A`
    -- unfold simutaneous and get an arbitrary bound `B`
    intro B
    -- we have to find a reachable marking `m` that exceeds `B` at all places in `A`
    -- `node` is ω-coverable
    let nodeCoverable := omegaCoverableFrom_of_coveringLTS_canReach hnode
    -- therefore any K-concretisation of `node.marking` is coverable, e.g. `K = B + 1`
    obtain ⟨m, hreach, hcover⟩ := nodeCoverable.coverable_concretise (B + 1)
    -- `m p > B` for all `p ∈ A`, and `m` is reachable from `m₀`
    use m, hreach
    -- show that `m p > B` for all `p ∈ A`
    intro p hp
    -- `m' p` comes from an `ω` and so its `K + 1`-concretisation is `B + 1`
    simpa [homega p hp] using hcover p


/-- A place is unbounded iff some reachable covering node has ω
at that place. This is simultaneous unboundedness for a singleton. -/
theorem placeUnboundedFrom_iff_exists_omega [Finite T]
    (m₀ : Marking P) (p : P) :
    net.PlaceUnboundedFrom m₀ p ↔
      ∃ node, (coveringLTS net).CanReach (Node.initial m₀) node ∧
        node.marking p = ⊤ := by
  simpa [WeightedNet.simultaneouslyUnboundedFrom_singleton] using
    simultaneouslyUnboundedFrom_iff_exists_omega (net := net) m₀ ({p} : Set P)

/-- A place is bounded from `m₀` iff no reachable covering node has ω there. -/
theorem placeBoundedFrom_iff_no_omega [Finite T]
    (m₀ : Marking P) (p : P) :
    net.PlaceBoundedFrom m₀ p ↔
      ¬ ∃ node, (coveringLTS net).CanReach (Node.initial m₀) node ∧
        node.marking p = ⊤ := by
  classical
  rw [← placeUnboundedFrom_iff_exists_omega (net := net) m₀ p,
    net.placeUnboundedFrom_iff_not_placeBoundedFrom, not_not]

/-- A net is unbounded from `m₀` iff some reachable covering node
has ω at some place. -/
theorem unboundedFrom_iff_exists_omega [Finite T]
    (m₀ : Marking P) :
    (¬ net.BoundedFrom m₀) ↔
      ∃ node, (coveringLTS net).CanReach (Node.initial m₀) node ∧
        ∃ p, node.marking p = ⊤ := by
  classical
  -- exists an unbounded place
  rw [net.boundedFrom_iff_forall_placeBoundedFrom m₀, not_forall]
  -- not bounded is unbounded
  simp_rw [← net.placeUnboundedFrom_iff_not_placeBoundedFrom,
    placeUnboundedFrom_iff_exists_omega]
  constructor
  · rintro ⟨p, node, hnode, hpmarking⟩
    exact ⟨node, hnode, p, hpmarking⟩
  · rintro ⟨node, hnode, p, hpmarking⟩
    exact ⟨p, node, hnode, hpmarking⟩

/-- A net is bounded from `m₀` iff no reachable covering node
has ω at any place. -/
theorem boundedFrom_iff_no_omega [Finite T]
    (m₀ : Marking P) :
    net.BoundedFrom m₀ ↔
      ¬ ∃ node, (coveringLTS net).CanReach (Node.initial m₀) node ∧
        ∃ p, node.marking p = ⊤ := by
  classical
  simpa only [not_not] using (unboundedFrom_iff_exists_omega (net := net) m₀).not

/-- The reachable markings are finite iff no reachable covering
node has ω at any place. -/
theorem finite_reachable_iff_no_omega [Finite T]
    (m₀ : Marking P) :
    Finite {m : Marking P // net.Reachable m₀ m} ↔
      ¬ ∃ node, (coveringLTS net).CanReach (Node.initial m₀) node ∧
        ∃ p, node.marking p = ⊤ :=
  (net.finite_reachable_iff_boundedFrom m₀).trans (boundedFrom_iff_no_omega m₀)

end PetriNet.CoveringGraph
