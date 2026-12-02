/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.Coverability

/-!
# Acceleration operations on ω-markings

Provides operations for setting selected places of an ω-marking to ω while
leaving all other components unchanged.
-/

@[expose] public section

namespace PetriNet.OmegaMarking

/-- `accelerate A m` is the ω-marking obtained from `m` by replacing the
values at the chosen set `A` of places by `ω`. At every place outside `A`, it retains the value of `m`.-/
noncomputable def accelerate {P : Type*} (A : Set P)
    (m : OmegaMarking P) : OmegaMarking P := by
  classical
  exact fun p => if p ∈ A then ⊤ else m p

/-- Executable version of acceleration for a finite set of places. -/
def accelerateFinset {P : Type*} [DecidableEq P] (A : Finset P)
    (m : OmegaMarking P) : OmegaMarking P :=
  fun p => if p ∈ A then ⊤ else m p

/-- Adding ω at the places in `A` and zero elsewhere accelerates `m` on `A`. -/
theorem add_eq_accelerateFinset {P : Type*} [DecidableEq P]
    (A : Finset P) (m : OmegaMarking P) :
    m + (fun p => if p ∈ A then ⊤ else 0 : OmegaMarking P) =
      accelerateFinset A m := by
  funext p
  by_cases hp : p ∈ A <;> simp [accelerateFinset, hp]

/-- Accelerating a marking result in a larger marking. -/
theorem le_accelerateFinset {P : Type*} [DecidableEq P]
    (A : Finset P) (m : OmegaMarking P) : m ≤ accelerateFinset A m := by
  rw [← add_eq_accelerateFinset A m]
  exact le_self_add

/-- A place selected for acceleration has value `ω`. -/
@[simp]
theorem accelerate_apply_of_mem {P : Type*} {A : Set P}
    {m : OmegaMarking P} {p : P} (hp : p ∈ A) :
    accelerate A m p = ⊤ := by
  classical
  simp [accelerate, hp]

/-- A place not selected for acceleration retains its original value. -/
@[simp]
theorem accelerate_apply_of_not_mem {P : Type*} {A : Set P}
    {m : OmegaMarking P} {p : P} (hp : p ∉ A) :
    accelerate A m p = m p := by
  classical
  simp [accelerate, hp]

/-- Accelerating `A` and then `p` accelertes `A ∪ {p}`. -/
theorem accelerate_singleton_accelerateFinset {P : Type*} [DecidableEq P]
    (p : P) (A : Finset P) (m : OmegaMarking P) :
    accelerate ({p} : Set P) (accelerateFinset A m) =
      accelerateFinset (insert p A) m := by
  funext q
  by_cases hq : q = p <;> simp [accelerate, accelerateFinset, hq]

end PetriNet.OmegaMarking
