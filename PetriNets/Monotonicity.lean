/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.Reachability
import Mathlib.Algebra.Order.Sub.Unbundled.Basic

/-!
# Monotonicity of weighted P/T nets

Provides monotonicity results for the pointwise order on markings.
The pointwise order on markings `m₁ ≤ m₂` is defined by `m₁ p ≤ m₂ p` for every place `p`.

* An enabled transition remains enabled at any larger marking.
* Adding the same tokens to the source and target of a firing preserves that firing.
* A firing sequence from a larger source reaches a larger target.
* Reachability is preserved when the same tokens are added to the source
  and target.
* From a larger source, some reachable marking covers the original reachable
  target.

Later sections use these results to replay and combine firing sequences
that grow selected places.
-/
@[expose] public section
namespace PetriNet

variable {P T : Type*} {net : WeightedNet P T}

/-! ## One-step monotonicity -/

/-- A transition enabled at a marking remains enabled at any larger
marking. -/
theorem WeightedNet.Enabled.mono {m₁ m₂ : Marking P} {t : T}
    (h : net.Enabled m₁ t) (hle : m₁ ≤ m₂) :
    net.Enabled m₂ t := by
  intro p
  exact (h p).trans (hle p)

/-- If `t` fires from `m` to `m'`, then for any marking `d`,
`t` fires from `m + d` to `m' + d`. -/
theorem WeightedNet.Fires.add {m m' : Marking P} {t : T}
    (h : net.Fires m t m') (d : Marking P) :
    net.Fires (m + d) t (m' + d) := by
  rw [h.eq_firingResult, ← net.firingResult_add h.left d]
  exact (net.enabled_iff_fires_firingResult (m + d) t).mp (h.left.mono (by simp))

/-- A firing from a larger source reaches a target at least as large as the
original target. -/
theorem WeightedNet.Fires.mono {src tgt largerSrc : Marking P} {t : T}
    (h : net.Fires src t tgt) (hle : src ≤ largerSrc) :
    ∃ largerTgt, net.Fires largerSrc t largerTgt ∧ tgt ≤ largerTgt := by
  let extra := largerSrc - src
  have hsrc : src + extra = largerSrc := add_tsub_cancel_of_le hle
  refine ⟨tgt + extra, ?_, by simp⟩
  rw [← hsrc]
  exact h.add extra

/-! ## Firing-sequence monotonicity -/

/-- Extend `WeightedNet.Fires.add` to firing sequences: if `ts` fires from
`src` to `tgt`, then for any marking `d`, `ts` also fires from
`src + d` to `tgt + d`.
 -/
theorem WeightedNet.FiresSequence.add {src tgt : Marking P} {ts : List T}
    (h : net.FiresSequence src ts tgt) (d : Marking P) :
    net.FiresSequence (src + d) ts (tgt + d) := by
  induction h with
  | nil src =>
      exact WeightedNet.FiresSequence.nil (src + d)
  | cons head tail ih =>
      exact WeightedNet.FiresSequence.cons (WeightedNet.Fires.add head d) ih

/-- A firing sequence can be replayed from any larger source. The
target is shifted by the additional marking `largerSrc - src`. -/
theorem WeightedNet.FiresSequence.mono
    {src tgt largerSrc : Marking P} {ts : List T}
    (h : net.FiresSequence src ts tgt) (hle : src ≤ largerSrc) :
    net.FiresSequence largerSrc ts (tgt + (largerSrc - src)) := by
  have hsrc : src + (largerSrc - src) = largerSrc := by
    funext p
    exact Nat.add_sub_of_le (hle p)
  have hshifted := h.add (largerSrc - src)
  rw [hsrc] at hshifted
  exact hshifted

/-! ## Reachability monotonicity -/

/-- Extend `WeightedNet.FiresSequence.add` to reachability: if `tgt` is
reachable from `src`, then `tgt + d` is reachable from `src + d` for any
marking `d`. -/
theorem WeightedNet.Reachable.add {src tgt : Marking P}
    (h : net.Reachable src tgt) (d : Marking P) :
    net.Reachable (src + d) (tgt + d) := by
  rcases h with ⟨ts, hts⟩
  have hts_add := WeightedNet.FiresSequence.add hts d
  -- The same firing sequence witnesses both reachability statements.
  use ts

/-- Reachability is monotonic: if `m₁ ≤ m₂` and `m₁'` is reachable from `m₁`,
then there is an `m₂'` reachable from `m₂` such that `m₁' ≤ m₂'`. -/
theorem WeightedNet.Reachable.mono {m₁ m₂ m₁' : Marking P}
    (hreach : net.Reachable m₁ m₁')
    (hle : m₁ ≤ m₂) :
    ∃ m₂', net.Reachable m₂ m₂' ∧ m₁' ≤ m₂' := by
  obtain ⟨ts, hts⟩ := hreach
  -- The same firing sequence reaches `m₁' + (m₂ - m₁)` from `m₂`
  exact ⟨m₁' + (m₂ - m₁), ⟨ts, hts.mono hle⟩, by simp⟩

/-! ## Growth at places -/

/-- `src <[p] tgt` means that `src ≤ tgt` and `tgt` is
strictly larger at place `p`.

The value type in this definition is polymorphic, so the relation applies to any
order. In particular, it can be used with ordinary markings,
ω-markings, or vectors represented by `Fin n → α`, and matrix rows. -/
def Marking.GrowsAt {α : Type*} [LE α] [LT α]
    (src tgt : P → α) (p : P) : Prop :=
  src ≤ tgt ∧ src p < tgt p

/-- Strict growth notation. -/
notation:50 src " <[" p "] " tgt => Marking.GrowsAt src tgt p

/-- `Marking.GrowsOn src tgt A` means that `src ≤ tgt` and `tgt` is strictly larger
than `src` at every place in the finite set `A`.

Although we do ot provide a notation for growth on a set, we may
use `src <[A] tgt` in the documentation.
-/
def Marking.GrowsOn {α : Type*} [LE α] [LT α]
    (src tgt : P → α) (A : Finset P) : Prop :=
  src ≤ tgt ∧ ∀ p ∈ A, src p < tgt p

/-- Growth on a singleton set is growth at its unique place. -/
@[simp]
theorem Marking.growsOn_singleton {α : Type*} [LE α] [LT α]
    [DecidableEq P] (src tgt : P → α) (p : P) :
    Marking.GrowsOn src tgt {p} ↔ src <[p] tgt := by
  simp [Marking.GrowsOn, Marking.GrowsAt]

/-- A nondecreasing firing sequence which strictly grows every place in `A`. -/
def WeightedNet.FiresSequence.GrowsOn (net : WeightedNet P T)
    (src : Marking P) (ts : List T) (tgt : Marking P) (A : Finset P) : Prop :=
  net.FiresSequence src ts tgt ∧ Marking.GrowsOn src tgt A

/-! ## Replaying a firing sequence -/

/-- A nondecreasing (growsOn ∅) firing sequence can be fired again from its target,
and the second firing adds the same marking difference as the first.
If
```text
src ──ts──▶ tgt
```
and `src ≤ tgt` then
```text
tgt ──ts──▶ tgt + (tgt - src)
```
-/
theorem WeightedNet.FiresSequence.fire_again
    {src tgt : Marking P} {ts : List T}
    (hseq : net.FiresSequence src ts tgt) (hle : src ≤ tgt) :
    net.FiresSequence tgt ts (tgt + (tgt - src)) := by
  exact hseq.mono hle

/-! ## Combining growth sequences -/

/-- Combine non-decreasing firing sequences `σ₁` and `σ₂` starting at `src`
into a single non-decreasing firing sequence.

The sequence `σ₁` strictly increases every place in `A`, and
`σ₂` strictly increases the polaces in the set `B`.

It follows that from the two firing sequences
```text
              ╭── σ₁ ──▶ m₁ and src <[A] m₁
src ──────────┤
              ╰── σ₂ ──▶ m₂ and src <[B] m₂
```
we can construct the combined sequence
```text
src ── σ₁ ──▶ m₁ ── σ₂ ──▶ m₂ + (m₁ - src) = tgt  and src <[A ∪ B] tgt
```

The combination works as follows:
1. Fire `σ₁` from `src` to reach `grownA`.
2. as `src <[A] grownA` which implies `src ≤ grownA`, we can replay `σ₂` from `grownA`.
3. as σ₂ is non-decreasing, σ₂ cannot undo (decrease) the strict growth of σ₁ on `A`.
4. finally σ₂ strictly increases every place in `B`.
5. overall the sequence `σ₁ ++ σ₂` strictly increases every place in `A ∪ B`.


-/
theorem WeightedNet.FiresSequence.combine_growth_firing_sequences
    [DecidableEq P] (A B : Finset P)
    {src m₁ m₂ : Marking P} {σ₁ σ₂ : List T}
    (hgrowsA : WeightedNet.FiresSequence.GrowsOn net src σ₁ m₁ A)
    (hgrowsB : WeightedNet.FiresSequence.GrowsOn net src σ₂ m₂ B) :
    ∃ tgt,
      WeightedNet.FiresSequence.GrowsOn net src
        (σ₁ ++ σ₂) tgt (A ∪ B) := by
  -- σ₂ can fire from m₁ since src ≤ m₁ (monotonicity of firing sequences).
  have hFiresσ₂FromMm₁ := hgrowsB.1.mono hgrowsA.2.1
  -- use the firing sequence σ1 ++ σ₂ from src that reaches m'₂ = m₂ + (m₁ - src)
  let m'₂ := m₂ + (m₁ - src)
  -- Prove some useful inequalities about the new marking m'₂
  have h₁: src ≤ m₁ := hgrowsA.2.1
  have h₂: m'₂ ≥ m₁ := by
    calc
      m'₂ = m₂ + (m₁ - src) := by rfl
      _   = (m₂ + m₁) - src := (add_tsub_assoc_of_le h₁ m₂).symm
      _   = (m₁ + m₂) - src := by rw [add_comm m₂ m₁]
      _  = m₁ + (m₂ - src)  := (add_tsub_assoc_of_le  hgrowsB.2.1 m₁)
      _ ≥ m₁ := by simp
  have h₃: m'₂ ≥ m₂ := by
    calc
      m'₂ = m₂ + (m₁ - src) := rfl
      _ ≥ m₂ := by simp
  -- refine the goal and we need to show that m'₂ grows on A ∪ B
  refine ⟨m'₂, hgrowsA.1.append hFiresσ₂FromMm₁, ?_ ⟩
  constructor
  -- src <= m'₂
  · exact  h₁.trans h₂
  -- show that src p < m'₂ p for p ∈ A ∪ B
  · intro p hp
    rcases Finset.mem_union.mp hp with hpA | hpB
    -- p ∈ A,  σ₁ strictly increases p
    · have hq : src p < m₁ p := by
        exact hgrowsA.2.2 p hpA
      have hq' : m₁ p  ≤  m'₂ p := by exact h₂ p
      exact hq.trans_le hq'
    -- p ∈ B,  σ₂ strictly increases p
    · have hq' : m₂ p ≤ m'₂ p := by exact h₃ p
      have hq'' : src p < m₂ p := by exact hgrowsB.2.2 p hpB
      exact hq''.trans_le hq'

/-- Given, for each `p ∈ A`, a firing sequence from `src`
that strictly grows `p`, combine these sequences into a single
firing sequence from `src` that strictly grows every place in `A`.

For each `p ∈ A`, suppose a sequence `σₚ` fires from `src`, strictly
increases the token count at `p`, and leaves every place with at least
its starting token count. We can replay each sequence in turn from the initial marking
and this sequence will strictly grow every place in `A`.

The proof uses the combination result `WeightedNet.FiresSequence.combine_growth_firing_sequences` to merge the individual growth sequences into a single sequence that grows all of `A`.

For the empty set `A`, the combined growth sequence is simply the empty sequence, and the target marking is the source marking itself.
For the non-empty set `A`, we can split `A` as `{q} ∪ B` with `q ∈ A` and `B = A \ {q}`.
It follows that induction hypothesis holds for `B` that is a smaller set than `A`, and we have:

```text
      ╭── σ_B ──▶ grownB  and src <[B] grownB
src ──┤
      ╰── σ_q ──▶ grownQ  and src <[{q}] grownQ
```
Using the combination lemma `WeightedNet.FiresSequence.combine_growth_firing_sequences`,
we can obtain a growing firing sequence :
```text
src ── σ_B ──▶ grownB ── σ_q ──▶ tgt  and src <[A] tgt
```
-/
theorem WeightedNet.FiresSequence.exists_combined_growth_from
    (src : Marking P) (A : Finset P)
    (hsegments : ∀ p ∈ A, ∃ σ tgt,
      WeightedNet.FiresSequence.GrowsOn net src σ tgt {p}) :
    ∃ σ tgt,
      WeightedNet.FiresSequence.GrowsOn net src σ tgt A := by
  -- we need to split p = q or p ≠ q
  classical
  -- induction on set A
  induction A using Finset.induction with
  | empty => exact ⟨[], src, WeightedNet.FiresSequence.nil src, le_rfl, by simp⟩
  -- set A is of the form `insert q B`
  | @insert q B hq ih =>
      -- Use the induction hypothesis on B to get the combined growth sequence σ_B
      -- for the places in B
      obtain ⟨σ_B, grownB, hgrowsB⟩ :=
        ih (fun p hp => hsegments p (by simp [hp]))
      -- get the growth sequence σ_q for q
      obtain ⟨σ_q, grownQ, hgrowsQ⟩ :=
        hsegments q (by simp)
      -- Use the combine_growth_firing_sequences lemma to merge the sequences for B and {q}
      obtain ⟨combined, hcombined⟩ :=
        WeightedNet.FiresSequence.combine_growth_firing_sequences B {q} hgrowsB hgrowsQ
      -- we have a combined sequence σ_B ++ σ_q for A
      exact ⟨σ_B ++ σ_q, combined, by
        simpa only [Finset.union_singleton] using hcombined⟩

/-- If foreach place `pᵢ ∈ A`, we have a firing sequence `σᵢ` from `srcᵢ` to `base` that
ensures `srcᵢ <[pᵢ] base`, we can combine and shift the sequences  into a single
firing sequence `σ` from `base` to reach `tgt` with `base <[A] tgt`.


Assume each original sequence starts at `srcᵢ` and is such that `srcᵢ <[pᵢ] base`:

```text
src₁ ── σ₁ ──╮
src₂ ── σ₂ ──┼──▶ base and srcᵢ <[pᵢ] base
  ⋮            │
srcₙ ── σₙ ──╯
```

First since `srcᵢ ≤ base`, each `σᵢ` can fire again from `base` and we can obtain firing sequences
```text
base ── σᵢ ──▶ tgtᵢ = base + (base - srcᵢ)  and base <[pᵢ] tgtᵢ
```
Second, we can use our same-source combination lemma to obtain a strictly growing firing sequence from `base`:
```text
base ── σ ──▶ tgt with base <[A] tgt
```
-/
theorem WeightedNet.FiresSequence.exists_combined_growth_shifted
    (base : Marking P) (A : Finset P)
    (hgrowsp : ∀ p ∈ A, ∃ src σ,
      net.FiresSequence src σ base ∧ src <[p] base) :
    ∃ σ tgt,
      WeightedNet.FiresSequence.GrowsOn net base σ tgt A := by
  classical
  -- Get the combined growth sequence from the individual sequences for each place in A
  apply WeightedNet.FiresSequence.exists_combined_growth_from base A
  -- Show that for each `p ∈ A`, there exists a growth sequence from `base` that grows `p`
  intro p hp
  -- get a growing sequence for place `p` from `src` to `base`
  obtain ⟨src, σ, hseq, hgrows⟩ := hgrowsp p hp
  -- Show that the sequence can fire from `base`
  refine ⟨σ, base + (base - src), hseq.fire_again hgrows.1, ?_⟩
  rw [Marking.growsOn_singleton]
  -- The target marking `tgt` is `base + (base - src)` and it grows `p` from `base`
  exact ⟨by simp, by simp [Nat.sub_pos_of_lt hgrows.2]⟩

end PetriNet
