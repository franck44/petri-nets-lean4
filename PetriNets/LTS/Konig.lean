/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import Cslib.Foundations.Semantics.LTS.OmegaExecution
import Mathlib.Data.Set.Finite.Lattice

/-!
# König's lemma via successors with infinitely many reachable states

Provides a direct proof of König's lemma for finitely branching labelled
transition systems. At each step, choose an immediate successor from which
infinitely many states are still reachable.

For each state and label, `ImageFinite` gives a finite set of successors.
Since `T` is finite, the union over all labels is finite, so every state has
finitely many immediate successors. A deterministic LTS has at most one
successor per state and label, and Cslib supplies its `ImageFinite` instance.
-/

public section

namespace Cslib.LTS

variable {State T : Type*} (lts : LTS State T)

/-! ## Reachability -/

section Reachability

/-- The set of states reachable from `s`. -/
@[expose] def reachableFrom (s : State) : Set State :=
  {s' | lts.CanReach s s'}

/-- The immediate successors of a state. -/
def successors (s : State) : Set State :=
  {s' | ∃ a, lts.Tr s a s'}

/-- The states reachable from `s` are the union of `{s}` and the states
reachable from each immediate successor of `s`. -/
private theorem reachable_eq_self_union_isucc (s : State) :
    lts.reachableFrom s =
      {s} ∪ ⋃ t ∈ lts.successors s, lts.reachableFrom t := by
  -- expand reachableFrom definition
  ext v
  -- we show double inclusion
  constructor
  · rintro ⟨σ, hexec⟩
    -- there is a path s -[σ]-> v
    cases σ with
    | nil =>
        -- v is s itself
        have : s = v := MTr.nil_eq lts hexec
        exact Or.inl (Set.mem_singleton_iff.mpr this.symm)
    | cons a ts =>
        -- v is reachable from an immediate successor of s
        -- get a successor s' such that s -[a]-> s' and v is reachable from s'
        obtain ⟨s', htr, htail⟩ := MTr.cons_iff.mp hexec
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨s', ⟨a, htr⟩, ts, htail⟩)
  · intro hv
    -- v is s or reachable from an immediate successor of s
    rcases hv with hs | hsucc
    · rw [Set.mem_singleton_iff.mp hs]
      exact CanReach.refl lts s
    · obtain ⟨_, ⟨a, htr⟩, ts, htail⟩ := Set.mem_iUnion₂.mp hsucc
      exact ⟨a :: ts, htail.stepL htr⟩

end Reachability

/-! ## König's lemma -/

/- we need a finitely branching graph, and an image finite LTS (can be non-deterministic
but with finite image for each label). -/
variable [Finite T] [lts.ImageFinite]

/-- If infinitely many states are reachable from `s`, some immediate successor
of `s` also has infinitely many reachable states. -/
theorem exists_successor_infinite_reachable (s : State)
    (hinfinite : (lts.reachableFrom s).Infinite) :
    ∃ s' ∈ lts.successors s, (lts.reachableFrom s').Infinite := by
  classical
  -- by contradiction
  by_contra! h
  -- each successor has finitely many reachable states
  -- s has finitely many successors
  have hfinite : (lts.successors s).Finite :=
    (Set.finite_iUnion fun a => Set.toFinite (lts.image s a)).subset
      (fun _ ⟨a, htr⟩ => Set.mem_iUnion.mpr ⟨a, htr⟩)
  -- each successor has a finite reachable set, so their union is finite
  have hfinitesucc : (⋃ t ∈ lts.successors s, lts.reachableFrom t).Finite :=
    hfinite.biUnion h
  -- reachable from s is s union the reachable states from its immediate successors
  rw [reachable_eq_self_union_isucc lts s] at hinfinite
  -- s union finite successors is finite
  let htotalfinite := (Set.finite_singleton s).union hfinitesucc
  -- reachable from s is finite, contradiction
  exact hinfinite htotalfinite

/-- If infinitely many states are reachable from `init`, there is an infinite
execution starting at `init`. At each step, choose an immediate successor
from which infinitely many states are still reachable. -/
theorem konig_weak
    (init : State) (hinfinite : (lts.reachableFrom init).Infinite) :
    ∃ (states : Cslib.ωSequence State) (labels : Cslib.ωSequence T),
      lts.OmegaExecution states labels ∧ states 0 = init := by
  classical
  -- define the set of states that have infinitely many reachable states
  let infiniteReach := {s : State // (lts.reachableFrom s).Infinite}
  -- each state in infiniteReach has a labelled step to another state in infiniteReach
  have hexistsToInf : ∀ s : infiniteReach, ∃ (s' : infiniteReach) (a : T), lts.Tr s.val a s'.val := by
    intro s
    obtain ⟨t, ⟨a, htr⟩, ht⟩ :=
      exists_successor_infinite_reachable lts s.val s.property
    exact ⟨⟨t, ht⟩, a, htr⟩
  -- get an infinite successor function mapping an infiniteReach to another infiniteReach
  -- and a transition label for that step
  choose toNextInfinite labelAt htr using hexistsToInf
  -- the init state is in infiniteReach
  let start : infiniteReach := ⟨init, hinfinite⟩
  -- now define the infinite execution starting from init
  let infbranch : ℕ → infiniteReach := Nat.rec start (fun _ s => toNextInfinite s)
  -- the states and labels
  let states : Cslib.ωSequence State := ⟨fun n => (infbranch n).val⟩
  let labels : Cslib.ωSequence T := ⟨fun n => labelAt (infbranch n)⟩
  -- use them as witnesses
  use states, labels
  -- show that each step is lts.Tr and states[0] = init
  exact ⟨fun n => htr (infbranch n), rfl⟩

end Cslib.LTS
