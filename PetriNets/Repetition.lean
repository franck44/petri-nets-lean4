/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.Monotonicity

/-!
# Budgeted repetition of firing sequences

Provides loss budgets for repeating firing sequences that may decrease the number
at some places.

The goal is to compute the required number of tokens needed at the beginning to safely repeat a firing sequence.
-/

@[expose] public section

namespace PetriNet

variable {P T : Type*} {net : WeightedNet P T}

/-! ## Repetition with a loss budget -/

/-- If `src - ts -> tgt`, then `tgt + (src - tgt) - ts -> tgt + (tgt - src)`.

Let `loss = src - tgt` and `gain = tgt - src`. Since `tgt + loss` and
`src + gain` are both the pointwise maximum of `src` and `tgt`, they are equal.
By additivity, `ts` fires from `src + gain` to `tgt + gain`. Substituting
`tgt + loss` for `src + gain` gives the claimed firing.
-/
theorem WeightedNet.FiresSequence.balance_loss_gain
    {src tgt : Marking P} {ts : List T}
    (hseq : net.FiresSequence src ts tgt) :
    net.FiresSequence (tgt + (src - tgt)) ts (tgt + (tgt - src)) := by
  -- we want to apply hseq.add with tgt - src. Prove that
  -- tgt + (src - tgt) is the same as src + (tgt - src)
  have hbalance : tgt + (src - tgt) = src + (tgt - src) := by
    funext p
    change tgt p + (src p - tgt p) = src p + (tgt p - src p)
    calc
      tgt p + (src p - tgt p) = max (tgt p) (src p) := add_tsub_eq_max
      _ = max (src p) (tgt p) := max_comm _ _
      _ = src p + (tgt p - src p) := add_tsub_eq_max.symm
  -- rewrite source of goal
  rw [hbalance]
  -- use additivity of firing sequences
  exact hseq.add (tgt - src)

/-- Assume we have a firing sequence `src -- ts --> tgt`.
We would like to repeat the firing of `ts`  `n` more times after the initial firing.

For any firing of `ts` from `src` to `tgt`, we have `src + gain = tgt + loss` with
`loss = src - tgt` and `gain = tgt - src`.

To guarantee a second firing of `ts`, we just need the first firing to end at a marking covering `src`.
To do so we can compensate for the `loss` at the beginning and by additivity:
```text
src + loss ── ts ──▶ tgt + loss
```
because `tgt + loss = src + gain` we can fire `ts` a second time:
```text
tgt + loss = src + gain ── ts ──▶ tgt + gain
```
and overall:
```text
src + loss ── ts, ts ──▶ tgt + gain
```
This can be generalised to `n + 1` firings of `ts`:
```text
src + n • loss ── ts, ts, …, ts ──▶ tgt + n • gain
```

For example, suppose `ts` takes `(5, 2)` to `(3, 3)`. Each execution
loses two tokens at the first place `(2, 0)` and gains one at the second `(0, 1)`.
To fire `ts` three times, add four tokens at the first place, `2 × (2,0)`:

```text
(9, 2) ──ts──▶ (7, 3) ──ts──▶ (5, 4) ──ts──▶ (3, 5)
```
 -/
theorem WeightedNet.FiresSequence.repeat_with_budget
    {src tgt : Marking P} {ts : List T}
    (hseq : net.FiresSequence src ts tgt) (n : ℕ) :
    net.FiresSequence
      (src + n • (src - tgt))
      (List.replicate (n + 1) ts).flatten
      (tgt + n • (tgt - src)) := by
  induction n with
  | zero => simpa using hseq
  | succ n ih =>
      -- loss = src - tgt and gain = tgt - src
      -- if  src - ts -> tgt, then tgt + loss - ts -> tgt + gain
      -- and we can add n • (tgt - src) to both sides.
      have hlast := hseq.balance_loss_gain.add (n • (tgt - src))
      -- now we know that tgt + loss + n • (tgt - src) - ts -> tgt + gain + n • (tgt - src)
      -- split the n + 2 firings of (list) ts into n + 1 and the final one
      rw [List.replicate_succ', List.flatten_append]
      rw [show [ts].flatten = ts by simp]
      -- (n + 2) ts = (n + 1) ts ++ ts
      -- split the goal source into n losses plus one extra for the final firing.
      rw [succ_nsmul (src - tgt) n, ← add_assoc src]
      -- use ih and add (src - tgt) to fire n + 1 times
      refine WeightedNet.FiresSequence.append (ih.add (src - tgt)) ?_
      -- the goal is the same as hlast upto associativity and commutativity of addition
      convert hlast using 1
      · exact add_right_comm tgt _ _
      · rw [succ_nsmul, ← add_assoc, add_right_comm tgt]

/-- If `src - ts -> tgt` and `src p < tgt p`, its budgeted
repetition of `n + 1` copies gains at least `n + 1` tokens
at `p` relative to the budgeted source.

The loss for `p` (`src p - tgt p`) is zero, and the gain for `p` (`tgt p - src p`) is positive.
-/
theorem WeightedNet.FiresSequence.repeat_with_budget_grows_at
    {src tgt : Marking P} {ts : List T} {p : P}
    (hseq : net.FiresSequence src ts tgt) (hp : src p < tgt p) (n : ℕ) :
    net.FiresSequence (src + n • (src - tgt))
      (List.replicate (n + 1) ts).flatten (tgt + n • (tgt - src)) ∧
    (src + n • (src - tgt)) p + (n + 1) ≤
      (tgt + n • (tgt - src)) p := by
  -- we know exactly how many tokens are gained at `p` for each repetition
  -- use repeat_with_budget
  refine ⟨hseq.repeat_with_budget n, ?_⟩
  -- simplify goal
  change src p + n * (src p - tgt p) + (n + 1) ≤
    tgt p + n * (tgt p - src p)
  -- we have src p - tgt p = 0 and can simplify the goal
  simp [Nat.sub_eq_zero_of_le hp.le]
  -- tgt p > src p so n ≤  n * (tgt p - src p)
  have : n ≤ n * (tgt p - src p) := Nat.le_mul_of_pos_right n (Nat.sub_pos_of_lt hp)
  omega


end PetriNet
