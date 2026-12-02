/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.OmegaMarking.Acceleration
public import PetriNets.Monotonicity

/-!
# Acceleration of ω-markings

Provides results on when acceleration preserves coverability in a weighted P/T net.

## References

* W. Reisig, *Understanding Petri Nets: Modeling Techniques, Analysis Methods,
  Case Studies*, Springer, 2013, Chapter 14.
  DOI: 10.1007/978-3-642-33278-4.
-/

@[expose] public section

namespace PetriNet

namespace OmegaMarking

/-! ## ω-places -/

/-- The finite set of places at which a given ω-marking has value `ω`.

For example, if a three-place marking has values

```text
m = (3, ω, ω),
```

then `omegaPlaces m` is the set containing the second and third places. The
function does not construct or enumerate ω-markings: it takes one marking and
records precisely which of its components are `ω`.

The result is a `Finset P` because the place type `P` is finite. It is obtained
by filtering the finite set of all places. -/
noncomputable def omegaPlaces {P : Type*} [Fintype P]
    (m : OmegaMarking P) : Finset P := by
  classical
  exact Finset.univ.filter fun p => m p = ⊤

/-- A place belongs to `omegaPlaces m` exactly when its value in `m` is `ω`.

This theorem is the membership interface for `omegaPlaces`: it allows proofs
to move between the finite-set statement `p ∈ omegaPlaces m` and the marking
equation `m p = ⊤`. -/
@[simp]
theorem mem_omegaPlaces {P : Type*} [Fintype P]
    {m : OmegaMarking P} {p : P} :
    p ∈ omegaPlaces m ↔ m p = ⊤ := by
  classical
  simp [omegaPlaces]

end OmegaMarking

/-! ## Coverability under acceleration -/

/-- Given an omega firing sequence `src - σ -> tgt` that stricly grows `p`
(and is non-decreasing at all places), it `tgt` is coverable, then `tgt`
accelerated at `p` is also coverable. -/
theorem WeightedNet.omegaCoverableFrom_accelerate_of_growsAt
    {P T : Type*} [Fintype P] {net : WeightedNet P T}
    {m₀ : Marking P} {src tgt : OmegaMarking P} {ts : List T} {p : P}
    (htgt : net.OmegaCoverableFrom m₀ tgt)
    (hexec : net.omegaMarkingLTS.MTr src ts tgt)
    (hgrowth : src <[p] tgt) :
    net.OmegaCoverableFrom m₀ (OmegaMarking.accelerate ({p} : Set P) tgt) := by
  classical
  -- reduce to K coverability for all K
  apply net.omegaCoverableFrom_iff_forall_kCoverableFrom.mpr
  intro K
  -- get a concrete firing sequence repeating `ts` K + 1 times
  obtain ⟨c_src, c_tgt, hc_srcBelow, hFiringRepeat, hgain, hc_tgtAbove⟩ :=
    net.exists_repeated_concrete_replay_grows_at hexec hgrowth (K + 1) K (Nat.succ_pos K)
  -- get a reachbale marking `m ≥ c_src`
  obtain ⟨m, hm, c_srcBelow⟩ := htgt c_src (hc_srcBelow.trans hgrowth.1)
  -- c_tgt is reachable from c_src firing the repeated sequence `ts` K + 1 times
  have hReach : net.Reachable c_src c_tgt := ⟨_, hFiringRepeat⟩
  -- get a target reachable marking `m' ≥ c_tgt` by monotonicity
  obtain ⟨m', hReachFromm, h_tgtAbove'⟩ := hReach.mono c_srcBelow
  -- `m'` is reachable
  have hReachable' : net.Reachable m₀ m' := hm.trans hReachFromm
  -- Prove that `m'` covers the accelerated target marking at `p`
  refine ⟨m', hReachable', fun q => ?_⟩
  by_cases hq : q = p
  · subst q
    have hp : K ≤ c_tgt p := by omega
    simpa [OmegaMarking.accelerate] using hp.trans (h_tgtAbove' p)
  · simpa [OmegaMarking.concretiseUniform, OmegaMarking.accelerate, hq] using
      (hc_tgtAbove q).trans (h_tgtAbove' q)

/-- Generalise single-place acceleration to a set of places.

Given omega firing sequences `src_p - σ_p -> tgt` that stricly grows `p`
(and are non-decreasing at all other places), it `tgt` is coverable, then `tgt`
accelerated at `A` is also coverable.

The proof applies the single-place acceleration theorem iteratively to each
place in `A`. Because each acceleration is non-decreasing at all other places, the single-place theorem can be applied iteratively.
There is no specific order required to accelerate the places in `A`. -/
theorem WeightedNet.omegaCoverableFrom_accelerateFinset_of_growsAt
    {P T : Type*} [Fintype P] [DecidableEq P] {net : WeightedNet P T}
    {m₀ : Marking P} {tgt : OmegaMarking P} (A : Finset P)
    (htgt : net.OmegaCoverableFrom m₀ tgt)
    (hwitness : ∀ p ∈ A, ∃ src ts,
      net.omegaMarkingLTS.MTr src ts tgt ∧ src <[p] tgt) :
    net.OmegaCoverableFrom m₀ (OmegaMarking.accelerateFinset A tgt) := by
  classical
  induction A using Finset.induction with
  | empty =>
      -- if we accelerate ∅, the target remains the same
      have heq : OmegaMarking.accelerateFinset ∅ tgt = tgt := by
        funext q
        simp [OmegaMarking.accelerateFinset]
      simpa [heq]
  | @insert p A hp ih =>
      -- accelerate `tgt` with `A` is coverable by the induction hypothesis on `A`
      have hTgtAccACover := ih (fun q hq => hwitness q (Finset.mem_insert_of_mem hq))
      -- get a witness firing sequence `src - σ -> tgt` for the single-place acceleration at `p`
      obtain ⟨src, ts, hexec, hgrowth⟩ := hwitness p (Finset.mem_insert_self p A)
      -- lift the witness by adding ω at the already accelerated places
      let d : OmegaMarking P := fun q => if q ∈ A then ⊤ else 0
      have ht : tgt + d = OmegaMarking.accelerateFinset A tgt :=
        OmegaMarking.add_eq_accelerateFinset A tgt
      have hgrowth' : (src + d) <[p] (tgt + d) :=
        ⟨add_le_add_left hgrowth.1 d, by simpa [d, hp] using hgrowth.2⟩
      -- split acceleration into the already accelerated part `A` and the new place `p`
      rw [← OmegaMarking.accelerate_singleton_accelerateFinset]
      -- replace the already accelerated part by `tgt + d`
      rw [← ht]
      -- show that accelerating `tgt + d` at `p` preserves coverability
      refine net.omegaCoverableFrom_accelerate_of_growsAt (ts := ts) ?_ ?_ hgrowth'
      -- we need `tgt + d` coverable and a firing sequence `src + d - σ -> tgt + d`
      · simpa [ht] using hTgtAccACover
      · exact net.omegaMTr_add hexec d

end PetriNet
