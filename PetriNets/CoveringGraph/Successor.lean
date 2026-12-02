/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.CoveringGraph.Node
public import PetriNets.CoveringGraph.Acceleration
public import PetriNets.Monotonicity

/-!
# Covering-graph successors

Provides the successor of a covering-graph node when firing a transition.

A successor ω-marking is obtained by first computing the raw firing result
and then accelerating it with respect to the complete history of the source
node.
-/

@[expose] public section

namespace PetriNet.CoveringGraph

variable {P T : Type*}
variable {net : WeightedNet P T}

/-- Decide whether `src` grows to `tgt` at `p` by checking that
`src ≤ tgt` pointwise and that `src p < tgt p`. This lets
`Node.acceleratedPlaces` decide whether a marking in the node history
witnesses growth at a candidate place. -/
instance instDecidableGrowsAt {P α : Type*} [LE α] [LT α]
    (src tgt : P → α) (p : P)
    [Decidable (src ≤ tgt)] [Decidable (src p < tgt p)] :
    Decidable (src <[p] tgt) := by
  unfold Marking.GrowsAt
  infer_instance

namespace Node

section FinitePlaces

variable [FinEnum P]

/-- The set of places that should be accelerated when `raw` is reached from `node`.
A place belongs to this set when some marking in the complete node history is
smaller or equal to `raw` and is strictly smaller at that place. -/
def acceleratedPlaces (raw : OmegaMarking P) (node : Node P) : Finset P :=
  Finset.univ.filter fun p =>
    ∃ a ∈ node.history, a <[p] raw

/-- A history marking witnessing growth at `p` selects `p` for
acceleration. -/
theorem mem_acceleratedPlaces {raw a : OmegaMarking P} {node : Node P}
    {p : P} (ha : a ∈ node.history) (hgrows : a <[p] raw) :
    p ∈ acceleratedPlaces raw node := by
  simp only [acceleratedPlaces, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨a, ha, hgrows⟩

end FinitePlaces

end Node

/-- The firing rule does not modify the places equal to `ω`. -/
theorem omegaPlaces_firingResult [Fintype P]
    (m : OmegaMarking P) (t : T) :
    OmegaMarking.omegaPlaces (net.omegaFiringResult m t) =
      OmegaMarking.omegaPlaces m := by
  ext p
  simp [OmegaMarking.mem_omegaPlaces, WeightedNet.omegaFiringResult]

/-- The successor accelerates the raw firing result with
the places that are selected by the complete history of `src`. -/
def successor [FinEnum P] (net : WeightedNet P T) (src : Node P)
    (t : T) : Node P :=
  let raw := net.omegaFiringResult src.marking t
  src ++ OmegaMarking.accelerateFinset (Node.acceleratedPlaces raw src) raw

@[simp]
theorem successor_marking [FinEnum P] (net : WeightedNet P T)
    (src : Node P) (t : T) :
    (successor net src t).marking =
      OmegaMarking.accelerateFinset
        (Node.acceleratedPlaces (net.omegaFiringResult src.marking t) src)
        (net.omegaFiringResult src.marking t) :=
  rfl

/-- The raw successor is below the accelerated successor. -/
theorem firingResult_le_successor [FinEnum P] (net : WeightedNet P T)
    (src : Node P) (t : T) :
    net.omegaFiringResult src.marking t ≤ (successor net src t).marking := by
  rw [successor_marking]
  exact OmegaMarking.le_accelerateFinset _ _

@[simp]
theorem successor_ancestors [FinEnum P] (net : WeightedNet P T)
    (src : Node P) (t : T) :
    (successor net src t).ancestors = src.history :=
  rfl

/-- Every place already equal to `ω` remains equal to `ω` in the
successor. -/
theorem successor_preserves_top [FinEnum P] (src : Node P) (t : T) {p : P}
    (hp : src.marking p = ⊤) :
    (successor net src t).marking p = ⊤ := by
  simp [successor, OmegaMarking.accelerateFinset, WeightedNet.omegaFiringResult, hp]

/-- Every place selected by the acceleration rule is `ω` in the successor. -/
theorem successor_eq_top_of_mem_acceleratedPlaces [FinEnum P]
    (src : Node P) (t : T) {p : P}
    (hp : p ∈ Node.acceleratedPlaces
      (net.omegaFiringResult src.marking t) src) :
    (successor net src t).marking p = ⊤ := by
  simp [successor, OmegaMarking.accelerateFinset, hp]

/-- A covering successor over-approximates an ordinary firing step.

If `src.marking` covers the concrete marking `m` and `m` fires `t` to `m'`,
then `t` is enabled at `src.marking` and the successor of `src` for `t` covers `m'`:

```text
          Fires t
    m --------------> m'
    |                  |
    | ≤                | ≤
    v                  v
src.marking ---------> successor.marking
```
-/
theorem fires_le_successor [FinEnum P]
    {m m' : Marking P} {src : Node P} {t : T}
    (hcover : m.toOmega ≤ src.marking) (hfires : net.Fires m t m') :
    net.OmegaEnabled src.marking t ∧
      m'.toOmega ≤ (successor net src t).marking := by
  -- a concrete firing can be lifted to an ω-firing
  have homegaFires : net.OmegaFires m.toOmega t m'.toOmega :=
    (net.fires_iff_omegaFires_toOmega m m' t).mp hfires
  -- by monotonicity we have a firing from `src` to `tgt ≥ m'`.
  obtain ⟨tgt, hsrcToTgt, hle⟩ := homegaFires.mono hcover
  -- `tgt` is equal to the raw successot of `src`
  have hsrcToTgtEq : tgt = net.omegaFiringResult src.marking t := by
    funext p
    exact hsrcToTgt.2 p
  -- we need to prove `t` enabled at `src` and the (accelerated) successor covers `m'`
  constructor
  · exact hsrcToTgt.1
  · apply hle.trans
    rw [hsrcToTgtEq]
    exact firingResult_le_successor net src t

/-- If a successor introduces no new `ω`-place, acceleration did not change
the raw firing result. -/
theorem successor_marking_eq_firingResult_of_omegaPlaces_eq [FinEnum P]
    (src : Node P) (t : T)
    (homega : OmegaMarking.omegaPlaces src.marking =
      OmegaMarking.omegaPlaces (successor net src t).marking) :
    (successor net src t).marking = net.omegaFiringResult src.marking t := by
  funext p
  by_cases hp : p ∈ Node.acceleratedPlaces
      (net.omegaFiringResult src.marking t) src
  · have htgtTop : (successor net src t).marking p = ⊤ :=
      successor_eq_top_of_mem_acceleratedPlaces src t hp
    have hpTgt : p ∈ OmegaMarking.omegaPlaces
        (successor net src t).marking := by
      rw [OmegaMarking.mem_omegaPlaces]
      exact htgtTop
    have hpSrc : p ∈ OmegaMarking.omegaPlaces src.marking := by
      rwa [homega]
    have hpRaw : p ∈ OmegaMarking.omegaPlaces
        (net.omegaFiringResult src.marking t) := by
      rw [omegaPlaces_firingResult]
      exact hpSrc
    rw [OmegaMarking.mem_omegaPlaces] at hpRaw
    exact htgtTop.trans hpRaw.symm
  · simp [successor, OmegaMarking.accelerateFinset, hp]

end PetriNet.CoveringGraph
