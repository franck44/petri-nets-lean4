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

/-! ## Boundedness and unboundedness in the covering LTS -/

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

/-- A set of places is simultaneously unbounded exactly when one reachable
covering-LTS node has ω at every place in the set. -/
theorem simultaneouslyUnboundedFrom_iff_exists_omega [Finite T]
    (m₀ : Marking P) (places : Set P) :
    net.SimultaneouslyUnboundedFrom m₀ places ↔
      ∃ node, (coveringLTS net).CanReach (Node.initial m₀) node ∧
        ∀ p ∈ places, node.marking p = ⊤ := by
  constructor
  · intro hunbounded
    classical
    obtain ⟨B, hB⟩ := exists_bound_for_finite_coordinates (net := net) m₀
    obtain ⟨m, hreach, hlarge⟩ := hunbounded B
    obtain ⟨node, hnode, hcover⟩ := coveringLTS_covers_of_reachable net hreach
    refine ⟨node, hnode, fun p hp => ?_⟩
    by_contra hfinite
    exact (Nat.not_le_of_lt (hlarge p hp))
      (ENat.natCast_le_natCast.mp ((hcover p).trans (hB hnode hfinite)))
  · rintro ⟨node, hnode, homega⟩ B
    obtain ⟨m, hreach, hcover⟩ :=
      (omegaCoverableFrom_of_coveringLTS_canReach hnode).coverable_concretise
        (B + 1)
    refine ⟨m, hreach, fun p hp => (Nat.lt_succ_self B).trans_le ?_⟩
    simpa [homega p hp] using hcover p

/-- A place is unbounded exactly when some reachable covering node has ω
at that place. This is simultaneous unboundedness for a singleton. -/
theorem placeUnboundedFrom_iff_exists_omega [Finite T]
    (m₀ : Marking P) (p : P) :
    net.PlaceUnboundedFrom m₀ p ↔
      ∃ node, (coveringLTS net).CanReach (Node.initial m₀) node ∧
        node.marking p = ⊤ := by
  simpa [WeightedNet.simultaneouslyUnboundedFrom_singleton] using
    simultaneouslyUnboundedFrom_iff_exists_omega (net := net) m₀ ({p} : Set P)

/-- A net is bounded from `m₀` exactly when no reachable covering node
has ω at any place. -/
theorem boundedFrom_iff_no_omega [Finite T]
    (m₀ : Marking P) :
    net.BoundedFrom m₀ ↔
      ¬ ∃ node, (coveringLTS net).CanReach (Node.initial m₀) node ∧
        ∃ p, node.marking p = ⊤ := by
  classical
  rw [net.boundedFrom_iff_forall_placeBoundedFrom m₀]
  have hplace (p : P) : net.PlaceBoundedFrom m₀ p ↔
      ¬ ∃ node, (coveringLTS net).CanReach (Node.initial m₀) node ∧
        node.marking p = ⊤ := by
    rw [← placeUnboundedFrom_iff_exists_omega (net := net) m₀ p,
      net.placeUnboundedFrom_iff_not_placeBoundedFrom, not_not]
  simp_rw [hplace]
  aesop

/-- The reachable markings are finite exactly when no reachable covering
node has ω at any place. -/
theorem finite_reachable_iff_no_omega [Finite T]
    (m₀ : Marking P) :
    Finite {m : Marking P // net.Reachable m₀ m} ↔
      ¬ ∃ node, (coveringLTS net).CanReach (Node.initial m₀) node ∧
        ∃ p, node.marking p = ⊤ :=
  (net.finite_reachable_iff_boundedFrom m₀).trans (boundedFrom_iff_no_omega m₀)

end PetriNet.CoveringGraph
