/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.Basic

/-!
# Firing sequences and reachability

Provides finite firing sequences (executions of a net), weakest predecessor markings,
and the reachability relation for weighted P/T nets, extending the one-step
firing semantics from `PetriNets.Basic`.

## References

* W. Reisig, *Understanding Petri Nets: Modeling Techniques, Analysis Methods,
  Case Studies*, Springer, 2013, especially "Sequential and Distributed Runs",
  pp. 35–49, and "Reachability in Elementary System Nets", pp. 141–145.
  DOI: 10.1007/978-3-642-33278-4.
* T. Murata, "Petri Nets: Properties, Analysis and Applications",
  *Proceedings of the IEEE* 77(4), 1989, Section IV-A, p. 547.
  DOI: 10.1109/5.24143.
-/

@[expose] public section

namespace PetriNet

variable {P T : Type*} {net : WeightedNet P T}

/-! ## Firing sequences - Executions -/

/-- `net.FiresSequence src ts tgt` means that firing the transitions in `ts`
from first to last takes marking `src` to marking `tgt`. -/
inductive WeightedNet.FiresSequence (net : WeightedNet P T) :
    Marking P → List T → Marking P → Prop where
  /-- The empty sequence leaves a marking unchanged. -/
  | nil (m) : net.FiresSequence m [] m
  /-- A nonempty sequence fires its head transition to the next
  marking `i`, then fires its tail from `i` to `tgt`. -/
  | cons {ts : List T} {src i tgt : Marking P} {t : T}
      (head : net.Fires src t i)
      (tail : net.FiresSequence i ts tgt) :
      net.FiresSequence src (t :: ts) tgt

/-- The marking obtained by applying the token updates of a transition list
from left to right.

Like `firingResult` (Basic), this is a total function: it computes the marking
that would result from firing all transitions in `ts` from `src`, but does not
imply that all transitions are actually enabled. -/
def WeightedNet.firingSequenceResult
    (net : WeightedNet P T) (src : Marking P) (ts : List T) : Marking P :=
  ts.foldl net.firingResult src

@[simp]
theorem WeightedNet.firingSequenceResult_nil
    (net : WeightedNet P T) (src : Marking P) :
    net.firingSequenceResult src [] = src :=
  rfl

@[simp]
theorem WeightedNet.firingSequenceResult_cons
    (net : WeightedNet P T) (src : Marking P) (t : T) (ts : List T) :
    net.firingSequenceResult src (t :: ts) =
      net.firingSequenceResult (net.firingResult src t) ts :=
  rfl

/-- Compute the firing result of a concatenation of two sequences. -/
theorem WeightedNet.firingSequenceResult_append
    (net : WeightedNet P T) (src : Marking P) (ts₁ ts₂ : List T) :
    net.firingSequenceResult src (ts₁ ++ ts₂) =
      net.firingSequenceResult (net.firingSequenceResult src ts₁) ts₂ := by
  simp only [WeightedNet.firingSequenceResult, List.foldl_append]

/-- The target of a valid firing sequence is exactly the marking computed by
`firingSequenceResult`. -/
theorem WeightedNet.FiresSequence.eq_firingSequenceResult
    {src tgt : Marking P} {ts : List T}
    (h : net.FiresSequence src ts tgt) :
    tgt = net.firingSequenceResult src ts := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
      rw [WeightedNet.firingSequenceResult_cons, ← head.eq_firingResult]
      exact ih

/-- Lift a standard firing to a singleton firing sequence. -/
theorem WeightedNet.FiresSequence.singleton
    {src tgt : Marking P} {t : T}
    (h : net.Fires src t tgt) : net.FiresSequence src [t] tgt := by
  exact WeightedNet.FiresSequence.cons h (WeightedNet.FiresSequence.nil tgt)

/-- Concatenate two firing sequences whose intermediate markings agree. -/
theorem WeightedNet.FiresSequence.append
    {src i tgt : Marking P} {ts₁ ts₂ : List T}
    (h₁ : net.FiresSequence src ts₁ i)
    (h₂ : net.FiresSequence i ts₂ tgt) :
    net.FiresSequence src (ts₁ ++ ts₂) tgt := by
  induction h₁ with
  | nil => exact h₂
  | cons head tail ih =>
      exact WeightedNet.FiresSequence.cons head (ih h₂)

/-- The result of firing two consecutive firing sequences is the firing result of
their concatenation. -/
theorem WeightedNet.FiresSequence.append_firingSequenceResult
    {src i tgt : Marking P} {ts₁ ts₂ : List T}
    (h₁ : net.FiresSequence src ts₁ i)
    (h₂ : net.FiresSequence i ts₂ tgt) :
    net.FiresSequence src (ts₁ ++ ts₂) (net.firingSequenceResult src (ts₁ ++ ts₂)) := by
  have h := h₁.append h₂
  rw [← h.eq_firingSequenceResult]
  exact h

/-- A transition sequence has a unique target marking when fired from a
source marking. -/
theorem WeightedNet.FiresSequence.deterministic
    {src tgt₁ tgt₂ : Marking P} {ts : List T}
    (h₁ : net.FiresSequence src ts tgt₁)
    (h₂ : net.FiresSequence src ts tgt₂) : tgt₁ = tgt₂ := by
  exact h₁.eq_firingSequenceResult.trans h₂.eq_firingSequenceResult.symm

/-! ## Weakest predecessor markings -/

/-- Compute the one-step weakest premarking for covering `target` by firing `t`.
The weakest premarking is the minimal marking from which firing `t` can cover the `target`.
It is defined by:
```text
weakestPreMarking(p) = pre(p,t) + (target(p) - post(p,t)).
```

The formula uses natural-number arithmetic. If `target p ≤ post p t`,
the subtraction gives zero and the premarking at `p` is just `net.pre p t`.

For example, suppose `t` consumes 2 tokens and produces 3 at `p`.

* With a target of 5 tokens, the premarking is `2 + (5 - 3) = 4`.
  Firing leaves 5 tokens at `p`.
* With a target of 1 token, the subtraction `1 - 3` truncates to zero,
  so the premarking is `2 + 0 = 2`. Firing leaves 3 tokens at `p`,
  which covers the target of 1.

The lemma `fires_firingResult_cover_of_weakestPreMarking_le`
proves that any source marking larger or equal to the weakest premarking can fire `t` and cover `target`. -/
def WeightedNet.weakestPreMarking (net : WeightedNet P T)
    (t : T) (target : Marking P) : Marking P := fun p =>
  net.pre p t + (target p - net.post p t)

/-- At each place, the weakest premarking contains at least the tokens consumed by `t`. -/
theorem WeightedNet.pre_le_weakestPreMarking
    (net : WeightedNet P T) (t : T) (target : Marking P) (p : P) :
    net.pre p t ≤ net.weakestPreMarking t target p := by
  simp [WeightedNet.weakestPreMarking]

/-- Compute the weakest premarking of a sequence of transitions for covering `target`.

The result is the marking obtained by back propagating the weakest premarking
from the target through the sequence of transitions.

```text
weakestPreMarkingSequence []       target = target
weakestPreMarkingSequence (t::ts)  target =
  weakestPreMarking t (weakestPreMarkingSequence ts target).
```

For example, with a single place, let `t₁` consume 2 tokens and produce 3, and let
`t₂` consume 4 tokens and produce 2.
Compute the weakest premarking for the sequence `[t₁, t₂]`:

* With a target of 3 tokens, the wpm before `t₂` is `4 + (3 - 2) = 5`.
  The wpm before `t₁` is then `2 + (5 - 3) = 4`. Firing the sequence
  takes the token count from 4 to 5 and then to 3.
* With a target of 1 token, `1 - 2` truncates to zero, so the demand
  before `t₂` is 4. The demand before `t₁` is then `2 + (4 - 3) = 3`.
  Firing the sequence takes the token count from 3 to 4 and then to 2,
  which covers the target of 1. -/
def WeightedNet.weakestPreMarkingSequence
    (net : WeightedNet P T) (ts : List T) (target : Marking P) : Marking P :=
  match ts with
  | [] => target
  | t :: rest =>
      net.weakestPreMarking t (net.weakestPreMarkingSequence rest target)

/-- The weakest premarking for a sequence `ts` for covering `target` can be computed using
any decomposition `ts = ts₁ ++ ts₂`.

First compute the weakest premarking of `target` for `ts₂`, then use that intermediate
marking as the target for `ts₁`. -/
theorem WeightedNet.weakestPreMarkingSequence_append
    (net : WeightedNet P T) (ts₁ ts₂ : List T) (target : Marking P) :
    net.weakestPreMarkingSequence (ts₁ ++ ts₂) target =
      net.weakestPreMarkingSequence ts₁
        (net.weakestPreMarkingSequence ts₂ target) := by
  induction ts₁ with
  | nil => rfl
  | cons t ts ih =>
      simp only [List.cons_append, WeightedNet.weakestPreMarkingSequence]
      rw [ih]

/-- Any source marking at least as large as the one-step weakest premarking can
fire `t` and cover `target`. -/
theorem WeightedNet.fires_firingResult_cover_of_weakestPreMarking_le
    (net : WeightedNet P T) (t : T) (target : Marking P)
    {src : Marking P} (hsrc : net.weakestPreMarking t target ≤ src) :
    net.Fires src t (net.firingResult src t) ∧
      target ≤ net.firingResult src t := by
  constructor
  · apply (net.enabled_iff_fires_firingResult src t).mp
    intro p
    exact (net.pre_le_weakestPreMarking t target p).trans (hsrc p)
  · intro p
    have hp := hsrc p
    simp [WeightedNet.weakestPreMarking] at hp ⊢
    omega

/-- Any source marking at least as large as the sequence weakest premarking can
fire `ts` and cover `target`. -/
theorem WeightedNet.firesSequence_cover_of_weakestPreMarkingSequence_le
    (net : WeightedNet P T) (ts : List T)
    (target : Marking P) {src : Marking P}
    (hsrc : net.weakestPreMarkingSequence ts target ≤ src) :
    net.FiresSequence src ts (net.firingSequenceResult src ts) ∧
      target ≤ net.firingSequenceResult src ts := by
  induction ts generalizing src with
  | nil =>
      exact ⟨WeightedNet.FiresSequence.nil src, hsrc⟩
  | cons t ts ih =>
      obtain ⟨hfirst, htailDemand⟩ :=
        net.fires_firingResult_cover_of_weakestPreMarking_le t
          (net.weakestPreMarkingSequence ts target) hsrc
      obtain ⟨htail, htarget⟩ := ih htailDemand
      exact ⟨WeightedNet.FiresSequence.cons hfirst htail, htarget⟩

/-! ## Reachability -/

/-- A marking `m'` is reachable from another marking `m` if there exists
a finite firing sequence from `m` to `m'`. -/
def WeightedNet.Reachable (net : WeightedNet P T)
    (m m' : Marking P) : Prop :=
  ∃ ts : List T, net.FiresSequence m ts m'

/-- Every marking is reachable from itself by the empty firing sequence. -/
@[refl]
theorem WeightedNet.Reachable.refl (net : WeightedNet P T)
    (m : Marking P) : net.Reachable m m := by
  exact ⟨[], WeightedNet.FiresSequence.nil m⟩

/-- Reachability is transitive. -/
@[trans]
theorem WeightedNet.Reachable.trans {net : WeightedNet P T}
    {m₁ m₂ m₃ : Marking P} (h₁ : net.Reachable m₁ m₂)
    (h₂ : net.Reachable m₂ m₃) : net.Reachable m₁ m₃ := by
  rcases h₁ with ⟨ts₁, hts₁⟩
  rcases h₂ with ⟨ts₂, hts₂⟩
  exact ⟨ts₁ ++ ts₂, WeightedNet.FiresSequence.append hts₁ hts₂⟩

-- TODO: Provide `IsRefl` and `IsTrans` instances if generic relation APIs need them.

end PetriNet
