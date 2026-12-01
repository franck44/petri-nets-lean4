/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.Reachability
public import PetriNets.Monotonicity
public import Cslib.Foundations.Semantics.LTS.Basic
import PetriNets.Repetition

/-!
# Coverability

Provides coverability definitions and results for weighted P/T nets, including ω-markings,
ω-firing semantics, and concretisations.

A marking `m` is coverable from an initial marking `m₀` when some marking
reachable from `m₀` contains at least as many tokens as `m` at every place.
Unlike reachability, coverability does not require `m` itself to be reached.

An ω-marking represents arbitrarily large token counts at selected places.
Its coverability means that every finite marking below it is coverable.

## References

* W. Reisig, *Understanding Petri Nets: Modeling Techniques, Analysis Methods,
  Case Studies*, Springer, 2013, Chapter 14.
  DOI: 10.1007/978-3-642-33278-4.
-/

@[expose] public section

namespace PetriNet

variable {P T : Type*} {net : WeightedNet P T}

/-! ## ω-markings and concretisations -/

/-- An ω-marking assigns either a natural-number token count or `ω` to each
place. To represent ω-markings, we can lift use Mathlib's extended natural
numbers `ℕ∞ = WithTop ℕ`.
The value `ω` is represented by `⊤` (top), and denotes an arbitrarily large token
count.

The order and arithmetic come from `ℕ∞ = WithTop ℕ`. In particular, for every
finite `n : ℕ`, we have `n ≤ ω`, `ω + n = n + ω = ω`, and `ω - n = ω`.
Consequently, consuming or producing a finite number of tokens at a place
labelled `ω` leaves that place labelled `ω`. We do not need to give `ω - ω`
a weighted P/T net interpretation because arc weights are always finite. -/
abbrev OmegaMarking (P : Type*) := P → ℕ∞

/-- Lift a concrete marking into an ω-marking. Every finite token count
is mapped to the corresponding value in `ℕ∞`; no place is mapped to
`ω`. -/
def Marking.toOmega (m : Marking P) : OmegaMarking P :=
  fun p => m p

@[simp]
theorem Marking.toOmega_apply (m : Marking P) (p : P) :
    m.toOmega p = m p :=
  rfl

/-- A concrete marking is canonically usable as an ω-marking.
We define a coercion from `Marking P` to `OmegaMarking P`, so that Lean
inserts `Marking.toOmega` whenever an `OmegaMarking` is expected in a
comparison. As a result, we can write, for example, `m ≤ mω`, with `m` a
concrete marking and `mω` an ω-marking, and Lean interprets it as
`m.toOmega ≤ mω`. -/
instance : Coe (Marking P) (OmegaMarking P) where
  coe := Marking.toOmega

/-- Concretise an ω-marking by replacing every `ω` component with the same
reserve `K`, while retaining the values of non-ω components.

```text
concretiseUniform (3, ω, 5, ω) K = (3, K, 5, K)
```
-/
def OmegaMarking.concretiseUniform
    (m : OmegaMarking P) (K : ℕ) : Marking P :=
  fun p => if m p = ⊤ then K else (m p).toNat

/-- At an `ω` component, `concretiseUniform` uses the supplied reserve. -/
@[simp]
theorem OmegaMarking.concretise_apply_of_eq_top
    {m : OmegaMarking P} {K : ℕ} {p : P}
    (hp : m p = ⊤) :
    m.concretiseUniform K p = K := by
  simp [OmegaMarking.concretiseUniform, hp]

/-- At a finite component, `concretiseUniform` retains its exact natural value. -/
theorem OmegaMarking.concretise_apply_of_ne_top
    {m : OmegaMarking P} {K : ℕ} {p : P}
    (hp : m p ≠ ⊤) :
    (m.concretiseUniform K p : ℕ∞) = m p := by
  simp only [OmegaMarking.concretiseUniform, hp, ↓reduceIte]
  exact ENat.natCast_toNat hp

/-- A concretisation is below its ω-marking. -/
theorem OmegaMarking.concretise_toOmega_le
    (m : OmegaMarking P) (K : ℕ) :
    m.concretiseUniform K ≤ m := by
  intro p
  by_cases hp : m p = ⊤
  · rw [Marking.toOmega_apply, concretise_apply_of_eq_top (K := K) hp, hp]
    exact le_top
  · exact (concretise_apply_of_ne_top hp).le


/-! ## ω-firing semantics -/

/-- A transition is enabled at an ω-marking when the ω-marking
is larger than the pre-incidence weight of the transition. -/
def WeightedNet.OmegaEnabled (net : WeightedNet P T)
    (m : OmegaMarking P) (t : T) : Prop :=
  ∀ p, (net.pre p t : ℕ∞) ≤ m p

/-- Increasing an ω-marking preserves transition enabledness.
If `t` is enabled at `m` and `m ≤ m'`, then `t` is also enabled at `m'`. -/
theorem WeightedNet.OmegaEnabled.mono
    {m m' : OmegaMarking P} {t : T}
    (h : net.OmegaEnabled m t) (hleq : m ≤ m') :
    net.OmegaEnabled m' t := by
  intro p
  exact (h p).trans (hleq p)

/-- The ω-marking obtained by firing `t` from `m`.

As for `firingResult`, this function is defined whether or not `t` is
enabled; `OmegaFires` additionally requires enabledness. -/
def WeightedNet.omegaFiringResult (net : WeightedNet P T)
    (m : OmegaMarking P) (t : T) : OmegaMarking P :=
  fun p => m p - net.pre p t + net.post p t

/-- `net.OmegaFires m t m'` means that `t` is enabled at the ω-marking `m`
and firing it produces `m'`. Subtraction and addition are those of `ℕ∞`, so a
component equal to `ω` remains equal to `ω`. -/
def WeightedNet.OmegaFires (net : WeightedNet P T)
    (m : OmegaMarking P) (t : T) (m' : OmegaMarking P) : Prop :=
  net.OmegaEnabled m t ∧
    ∀ p,
      m' p = m p - net.pre p t + net.post p t

/-- Adding the same ω-marking to the source and target preserves a firing. -/
theorem WeightedNet.OmegaFires.add
    {src tgt : OmegaMarking P} {t : T}
    (hfires : net.OmegaFires src t tgt) (d : OmegaMarking P) :
    net.OmegaFires (src + d) t (tgt + d) := by
  constructor
  -- enabledness
  · exact hfires.1.mono (by simp)
  -- equality of the target after firing
  · intro p
    -- arithmetic on ℕ∞
    have hpre := ENat.addLECancellable_of_ne_top (ENat.natCast_ne_top (net.pre p t))
    have hsub : src p - net.pre p t + d p = (src p + d p) - net.pre p t :=
      hpre.tsub_add_eq_add_tsub (hfires.1 p)
    calc
      tgt p + d p = src p - net.pre p t + net.post p t + d p := by rw [hfires.2 p]
      _ = (src p - net.pre p t + d p) + net.post p t := add_right_comm _ _ _
      _ = (src p + d p) - net.pre p t + net.post p t := by rw [hsub]

/-- Suppose `src₁ ≤ src₂` and transition `t` fires from `src₁` to `tgt₁`.
Then `t` also fires from `src₂` to some `tgt₂`, and `tgt₁ ≤ tgt₂`. -/
theorem WeightedNet.OmegaFires.mono
    {src₁ src₂ tgt₁ : OmegaMarking P} {t : T}
    (h₁ : net.OmegaFires src₁ t tgt₁)
    (hleq : src₁ ≤ src₂) :
    ∃ tgt₂, net.OmegaFires src₂ t tgt₂ ∧ tgt₁ ≤ tgt₂ := by
  -- we show that src1 +_d - t -> tgt₁ + d, with d = src₂ - src₁
  let d := src₂ - src₁
  -- use tgt₂ = tgt₁ + d as the new target
  use tgt₁ + d
  -- prove Fires and inequality between tgt₁ and tgt₂
  constructor
  · -- show that src₂ = src₁ + d
    have hsrc₂ : src₂ = src₁ + d := by
      rw [add_comm, tsub_add_cancel_of_le hleq]
    rw [hsrc₂]
    exact h₁.add d
  · -- show that tgt₁ ≤ tgt₂ i.e. tgt₁ ≤ tgt₁ + d
    simp

/-! ## ω-marking transition system -/

/-- The ω-marking semantics of `net` as a labelled transition
system. Its states are all ω-markings, its labels are the transitions of the
weighted P/T net, and its transition relation is ω-firing. -/
def WeightedNet.omegaMarkingLTS (net : WeightedNet P T) :
    Cslib.LTS (OmegaMarking P) T where
  Tr := net.OmegaFires

/-- An edge of the ω-marking LTS is exactly an ω-firing. -/
@[simp]
theorem WeightedNet.omegaMarkingLTS_tr_iff
    (net : WeightedNet P T) (src : OmegaMarking P) (t : T)
    (tgt : OmegaMarking P) :
    net.omegaMarkingLTS.Tr src t tgt ↔ net.OmegaFires src t tgt :=
  Iff.rfl

/-- Adding the same ω-marking to both endpoints preserves an executable
ω-firing sequence. -/
theorem WeightedNet.omegaMTr_add
    {src tgt : OmegaMarking P} {labels : List T}
    (hexec : net.omegaMarkingLTS.MTr src labels tgt)
    (d : OmegaMarking P) :
    net.omegaMarkingLTS.MTr (src + d) labels (tgt + d) := by
  induction hexec with
  | refl => exact Cslib.LTS.MTr.refl
  | stepL hfirst _ ih =>
      exact Cslib.LTS.MTr.stepL (hfirst.add d) ih

/-! ## Weakest ω-predecessors -/

/-- The weakest ω-marking from which firing `t` can cover `target`.

It is the ω-marking counterpart of `weakestPreMarking`: at every place it
contains the finite pre-incidence token count, together with the part of the target
not supplied by the post-incidence token count. -/
def WeightedNet.weakestPreOmegaMarking
    (net : WeightedNet P T) (t : T) (target : OmegaMarking P) :
    OmegaMarking P := fun p =>
  net.pre p t + (target p - net.post p t)

/-- The ω-valued and concrete weakest predecessor constructions agree on
concrete target markings (up to coercion). -/
@[simp]
theorem WeightedNet.weakestPreOmegaMarking_coe
    (net : WeightedNet P T) (t : T) (target : Marking P) :
    net.weakestPreOmegaMarking t target = net.weakestPreMarking t target := by
  funext p
  simp [WeightedNet.weakestPreOmegaMarking, WeightedNet.weakestPreMarking]

/-- Propagate an ω-marking target backwards across an ω-firing.

If `src - t -> tgt` and `target ≤ tgt`, then the weakest
ω-marking sufficient to cover `target` is below `src`. -/
theorem WeightedNet.weakestPreOmegaMarking_le_of_omegaFires
    {src tgt target : OmegaMarking P} {t : T}
    (hfires : net.OmegaFires src t tgt) (htarget : target ≤ tgt) :
    net.weakestPreOmegaMarking t target ≤ src := by
  intro p
  -- The post-incidence count is finite, so it can be cancelled in ℕ∞.
  have hpostnotω := ENat.natCast_ne_top (net.post p t)
  have hpost := ENat.addLECancellable_of_ne_top hpostnotω
  have htgtcount := hfires.2 p
  change (net.pre p t : ℕ∞) + (target p - net.post p t) ≤ src p
  calc
    (net.pre p t : ℕ∞) + (target p - net.post p t) ≤
        net.pre p t + (tgt p - net.post p t) :=
      add_le_add le_rfl (tsub_le_tsub_right (htarget p) _)
    _ = src p := by
      rw [htgtcount, hpost.add_tsub_cancel_right,
        add_tsub_cancel_of_le (hfires.1 p)]

/-! ## Relation with concrete firing semantics -/

/-- Lifting a concrete marking into an ω-marking preserves and reflects
enabledness. -/
theorem WeightedNet.enabled_iff_omegaEnabled_toOmega
    (net : WeightedNet P T) (m : Marking P) (t : T) :
    net.Enabled m t ↔ net.OmegaEnabled m t := by
  simp [WeightedNet.Enabled, WeightedNet.OmegaEnabled, Marking.toOmega]

/-- Lifting concrete source and target markings into the ω-markings
preserves and reflects firing. -/
theorem WeightedNet.fires_iff_omegaFires_toOmega
    (net : WeightedNet P T) (m m' : Marking P) (t : T) :
    net.Fires m t m' ↔ net.OmegaFires m t m' := by
  -- rewrite and casts
  simp only [WeightedNet.Fires, WeightedNet.OmegaFires,
    net.enabled_iff_omegaEnabled_toOmega m t, Marking.toOmega_apply,
    WeightedNet.firingResult_apply, ← ENat.natCast_sub, ← ENat.natCast_add,
    ENat.natCast_inj]

/-! ## Concrete predecessors of ω-firing -/

/-- If `src - σ -> tgt` is an omega firing sequence, and `demand ≤ tgt` is a concrete target,
then the weakest concrete premarking for (σ, demand) is below `src. -/
private theorem WeightedNet.weakestPreMarkingSequence_le_of_omegaMTr
    {src tgt : OmegaMarking P} {σ : List T} {demand : Marking P}
    (hexec : net.omegaMarkingLTS.MTr src σ tgt) (hdemand : demand ≤ tgt) :
    net.weakestPreMarkingSequence σ demand ≤ src := by
  induction hexec with
  | refl => exact hdemand
  | stepL hfirst _ ih =>
      -- unfold definition and simplify
      simp [WeightedNet.weakestPreMarkingSequence]
      exact net.weakestPreOmegaMarking_le_of_omegaFires hfirst (ih hdemand)

/-! ## Concrete replay of ω-firing sequences -/

/-- Every concrete marking `c ≤ ωm` is covered by a uniform
concretisation of `ωm`. -/
private theorem OmegaMarking.exists_uniform_concretise_ge [Fintype P]
    {m : OmegaMarking P} {c : Marking P} (hle : c ≤ m) :
    ∃ L : ℕ, c ≤ m.concretiseUniform L := by
  -- We choose the supremum over `c` as the uniform bound.
  let L := Finset.univ.sup c
  use L
  -- we have to prove `c p ≤ concretiseUniform L p` for all `p`
  intro q
  -- consider the case where `m q = ⊤`
  by_cases hq : m q = ⊤
  · rw [concretise_apply_of_eq_top hq]
    exact Finset.le_sup (Finset.mem_univ q)
  · apply ENat.natCast_le_natCast.mp
    rw [concretise_apply_of_ne_top hq]
    exact hle q

/-- Given `src - σ -> tgt` an ω-execution, and a K-concretisation of `tgt`,
there exists an `L` concretisation of `src` from which we can fire `σ` and reach
a marking covering K-concretisation of `tgt`. -/
private theorem WeightedNet.exists_replay_covering_target_concretisation
    [Fintype P]
    {src tgt : OmegaMarking P} {σ : List T}
    (hexec : net.omegaMarkingLTS.MTr src σ tgt)
    (K : ℕ) :
    ∃ (L : ℕ) (reached : Marking P),
      net.FiresSequence (src.concretiseUniform L) σ reached ∧
      tgt.concretiseUniform K ≤ reached := by
  -- define the weakest pre-marking for the target's K-uniform concretisation
  let pre := net.weakestPreMarkingSequence σ (tgt.concretiseUniform K)
  have tgtc_le_tgt : tgt.concretiseUniform K ≤ tgt := tgt.concretise_toOmega_le K
  -- Show that the weakest pre-marking is below `src`
  have hpre : pre ≤ src :=
    net.weakestPreMarkingSequence_le_of_omegaMTr hexec
      tgtc_le_tgt
  -- get a uniform L-concretisation that covers the weakest pre-marking
  obtain ⟨L, hprele⟩ := OmegaMarking.exists_uniform_concretise_ge hpre
  -- Fire `σ` from `pre` to a marking covering `tgt.concretiseUniform K`
  obtain ⟨hfire, hcover⟩ := net.firesSequence_cover_of_weakestPreMarkingSequence_le
    σ (tgt.concretiseUniform K) (src := pre) le_rfl
  -- Define the difference between the L concretisation and the weakest pre-marking
  let δ := src.concretiseUniform L - pre
  -- because `src.concretiseUniform L` covers `pre`, we have:
  have hsrc : pre + δ = src.concretiseUniform L :=
    add_tsub_cancel_of_le hprele
  -- Now use additivity to shift hfire by `δ`
  have hshifted := hfire.add δ
  -- simplify
  rw [hsrc] at hshifted
  -- use L, the shifted firing and inequalities on target markings
  exact ⟨L, _, hshifted, hcover.trans (by simp)⟩

/-- In the omega marking LTS, new omega values cannot
appear after a firing sequence. -/
private theorem WeightedNet.omegaMTr_preserves_finite
    {src tgt : OmegaMarking P} {σ  : List T} {p : P}
    (hexec : net.omegaMarkingLTS.MTr src σ tgt)
    (hsrc : src p ≠ ⊤) : tgt p ≠ ⊤ := by
  induction hexec with
  | refl => exact hsrc
  | stepL hfirst _ ih =>
      apply ih
      rw [hfirst.2 p]
      simp [hsrc, ENat.add_eq_top]

/--Given `src - σ -> tgt` an ω-execution with `src <[p] for some p,
and a K-concretisation of `tgt`, there exists an `L` concretisation of `src`
from which we can fire `σ` and reach a marking covering K-concretisation of `tgt`
where the place `p` strictly grows. -/
private theorem WeightedNet.exists_replay_covering_target_concretisation_grows_at
    [Fintype P]
    {src tgt : OmegaMarking P} {ts : List T} {p : P}
    (hexec : net.omegaMarkingLTS.MTr src ts tgt)
    (hgrowth : src p < tgt p) (K : ℕ) :
    ∃ (L : ℕ) (reached : Marking P),
      net.FiresSequence (src.concretiseUniform L) ts reached ∧
      tgt.concretiseUniform K ≤ reached ∧
      src.concretiseUniform L p + 1 ≤ reached p := by
  -- First obtain a replay that covers the target K-concretisation
  obtain ⟨L, reached, hfire, hcover⟩ :=
    net.exists_replay_covering_target_concretisation hexec K
  -- if `src p < something`, it cannot be the top element
  have hsrc : src p ≠ ⊤ := ne_top_of_lt hgrowth
  -- firing keeps place `p` finite at `tgt`
  have htgt := net.omegaMTr_preserves_finite hexec hsrc
  -- because p is finite we can prove:
  have hlt : src.concretiseUniform L p < tgt.concretiseUniform K p := by
    apply ENat.natCast_lt_natCast.mp
    rw [src.concretise_apply_of_ne_top hsrc,
      tgt.concretise_apply_of_ne_top htgt]
    exact hgrowth
  -- use the obtained L and reached as witnesses
  use L, reached
  exact ⟨hfire, hcover, hlt.trans_le (hcover p)⟩

/-- Suppose the concrete marking `base` is below the ω-marking `m` and
`base q ≤ reached q` at every finite place of `m`. Then
`base + n • (base - reached)` still lies below `m`.

At a finite place, the truncated difference `base q - reached q` is zero,
so adding the budget leaves the token count unchanged. At an ω-place, any
finite token count is below `ω`. -/
private theorem OmegaMarking.repeat_budget_le
    {m : OmegaMarking P} {base reached : Marking P}
    (hbase : base ≤ m)
    (hfinite : ∀ q, m q ≠ ⊤ → base q ≤ reached q) (n : ℕ) :
    base + n • (base - reached) ≤ m := by
  intro q
  by_cases hq : m q = ⊤
  · simp [hq]
  · change ((base q + n * (base q - reached q) : ℕ) : ℕ∞) ≤ m q
    rw [Nat.sub_eq_zero_of_le (hfinite q hq), Nat.mul_zero, Nat.add_zero]
    exact hbase q

/-- Repeat a concrete firing exactly `n` times while ensuring growth at a specific place.

Given an ω-firing sequence `src - σ - > tgt` with strict growth at place `p`,
we can construct a firing sequence `base - σ^n -> reached` that satisfies:
- `base ≤ src`
- `reached p ≥ base p + n` (`reached` has at least `n` more tokens at `p`)
- `reached ≥ tgt.concretiseUniform K` (the reached marking covers the target concretisation with budget `K`)
-/
theorem WeightedNet.exists_concrete_replay_repeated_growsAt
    [Fintype P]
    {src tgt : OmegaMarking P} {σ : List T} {p : P}
    (hexec : net.omegaMarkingLTS.MTr src σ tgt)
    (hgrowth : src <[p] tgt) (n K : ℕ) (hn : 0 < n) :
    ∃ base reached : Marking P,
      base ≤ src ∧
      net.FiresSequence base (List.replicate n σ).flatten reached ∧
      base p + n ≤ reached p ∧
      tgt.concretiseUniform K ≤ reached := by
  --  `succ n > 0` from the hypothesis hn : 0 < n
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  -- get a witness firing sequence from src.concretiseUniform L that covers tgt.concretiseUniform K
  obtain ⟨L, reached, hfire, hcover, hp⟩ :=
    net.exists_replay_covering_target_concretisation_grows_at hexec hgrowth.2 K
  -- the src marking of hfire is base
  let base := src.concretiseUniform L
  -- Add a budget to base to account for repeated losses in firings
  let start := base + n • (base - reached)
  -- The final marking includes the gains for each repeated firing.
  let finish := reached + n • (reached - base)
  -- Repeat the firing `n + 1` times, gaining at least `n + 1` tokens at `p`.
  obtain ⟨hrepeated, hgrowsp⟩ := hfire.repeat_with_budget_grows_at hp n
  -- Check that the starting budget fits and the final marking covers the demand.
  refine ⟨start, finish, ?_, hrepeated, hgrowsp, ?_⟩
  · apply OmegaMarking.repeat_budget_le (src.concretise_toOmega_le _) _ n
    intro q hq
    -- key argument: firing preserves omegas and finite components of the marking
    have htq := net.omegaMTr_preserves_finite hexec hq
    -- we know that `tgt.concretiseUniform K ≤ reached` (hcover)
    -- reduce the proof to src.concretise L ≤ tgt.concretiseUniform K
    apply (ENat.natCast_le_natCast.mp ?_).trans (hcover q)
    -- place q is not top neither in src nor in tgt
    rw [src.concretise_apply_of_ne_top hq, tgt.concretise_apply_of_ne_top htq]
    -- `src q ≤ tgt q` because `src <[p] tgt` implies non-decreasing at any `q`
    exact hgrowth.1 q
  · exact hcover.trans (show reached ≤ finish by simp [finish])

/-! ## Coverability -/

/-- A marking `m` is coverable from `m₀` when there is a marking `m'`
reachable from `m₀` such that `m ≤ m'`. The order on markings is pointwise:
`m ≤ m'` means that `m p ≤ m' p` for every place `p`. -/
def WeightedNet.CoverableFrom (net : WeightedNet P T)
    (m₀ m : Marking P) : Prop :=
  ∃ m', net.Reachable m₀ m' ∧ m ≤ m'

/-- An ω-marking `mω` is ω-coverable from `m₀` when every concrete
marking below `mω` is coverable from `m₀`.

Equivalently, the downward closure of `mω` among concrete markings is
contained in the downward closure of the reachable markings from `m₀`:

```text
∀ m, m ≤ mω → ∃ m', Reachable m₀ m' ∧ m ≤ m'.
```
-/
def WeightedNet.OmegaCoverableFrom (net : WeightedNet P T)
    (m₀ : Marking P) (mω : OmegaMarking P) : Prop :=
  ∀ m : Marking P, m ≤ mω → net.CoverableFrom m₀ m

/-- Obtain a reachable cover for a chosen concretisation of an
ω-coverable marking.

The marking `mω.concretiseUniform K` retains the exact finite components of
`mω` and uses `K` wherever `mω p = ω`. Since this concrete marking
is below `mω`, the definition of `OmegaCoverableFrom` supplies a reachable
marking `reached` which covers it:

```text
                mω
                 ▲
                 │ ≤
 mω.concretiseUniform K
                 │ ≤
                 ▼
              reached
                 ▲
                 │ Reachable
                 │
                m₀
```

Equivalently, the resulting reachable marking satisfies:

* if `mω p = (n : ℕ∞)` for some `n : ℕ`, then `n ≤ reached p`; and
* if `mω p = ω`, then `K ≤ reached p`.

The reachable witness may depend on the chosen uniform reserve `K`. -/
theorem WeightedNet.OmegaCoverableFrom.coverable_concretise
    {m₀ : Marking P} {mω : OmegaMarking P}
    (h : net.OmegaCoverableFrom m₀ mω) (K : ℕ) :
    net.CoverableFrom m₀ (mω.concretiseUniform K) := by
  exact h (mω.concretiseUniform K) (mω.concretise_toOmega_le K)

/-- An ω-marking `mω` is `K`-coverable from `m₀` when its concretisation with
`K` tokens at every `ω`-place is coverable from `m₀`. Its finite components
retain their exact values. -/
def WeightedNet.KCoverableFrom (net : WeightedNet P T)
    (m₀ : Marking P) (mω : OmegaMarking P) (K : ℕ) : Prop :=
  net.CoverableFrom m₀ (mω.concretiseUniform K)

/-- For finitely many places, ω-coverability is equivalent to `K`-coverability
for every `K`.

Thus it suffices to show that, for every `K`, one reachable marking covers the
finite components of `mω` and has at least `K` tokens at every `ω`-place. -/
theorem WeightedNet.omegaCoverableFrom_iff_forall_kCoverableFrom
    [Fintype P]
    {m₀ : Marking P} {mω : OmegaMarking P} :
    net.OmegaCoverableFrom m₀ mω ↔
      ∀ K, net.KCoverableFrom m₀ mω K := by
  classical
  constructor
  · intro hsound K
    exact hsound.coverable_concretise K
  · intro hrealise demand hdemand
    let K := ∑ p, demand p
    obtain ⟨reached, hreachable, hcover⟩ := hrealise K
    refine ⟨reached, hreachable, fun p => ?_⟩
    apply (show demand p ≤ mω.concretiseUniform K p by
      by_cases hp : mω p = ⊤
      · simp only [OmegaMarking.concretiseUniform, hp, ↓reduceIte]
        exact Finset.single_le_sum
          (fun q _ => Nat.zero_le (demand q)) (Finset.mem_univ p)
      · simp only [OmegaMarking.concretiseUniform, hp, ↓reduceIte]
        apply ENat.natCast_le_natCast.mp
        rw [ENat.natCast_toNat hp]
        exact hdemand p).trans
    exact hcover p

/-- The initial marking embedded as an ω-marking is ω-coverable from
itself. Every concrete marking below `m₀` is covered by the reachable
marking `m₀`. -/
theorem WeightedNet.omegaCoverableFrom_initial
    (net : WeightedNet P T) (m₀ : Marking P) :
    net.OmegaCoverableFrom m₀ m₀ := by
  intro m hle
  refine ⟨m₀, WeightedNet.Reachable.refl net m₀, ?_⟩
  intro p
  exact ENat.natCast_le_natCast.mp (hle p)

/- Transport a concrete firing cover through soundness of its abstract source.

```text
concreteSrc ──t──▶ concreteTgt
    │                 │
    ≤                 ≤
    │                 │
reachableSrc ──t──▶ reachableTgt

demand ≤ concreteTgt
```

Source soundness supplies `reachableSrc`; firing monotonicity supplies
`reachableTgt`, which covers `demand`. -/
private theorem coverableFrom_of_concrete_firing_cover
    {m₀ concreteSrc concreteTgt demand : Marking P}
    {src : OmegaMarking P} {t : T}
    (hsound : net.OmegaCoverableFrom m₀ src)
    (hsrcBelow : concreteSrc ≤ src)
    (hfires : net.Fires concreteSrc t concreteTgt)
    (hdemandBelow : demand ≤ concreteTgt) :
    net.CoverableFrom m₀ demand := by
  obtain ⟨reachableSrc, hreachableSrc, hconcreteSrcBelow⟩ :=
    hsound concreteSrc hsrcBelow
  have hconcreteReachable : net.Reachable concreteSrc concreteTgt :=
    ⟨[t], WeightedNet.FiresSequence.singleton hfires⟩
  obtain ⟨reachableTgt, hreachableTgt, hconcreteTgtBelow⟩ :=
    hconcreteReachable.mono hconcreteSrcBelow
  exact ⟨reachableTgt, hreachableSrc.trans hreachableTgt,
    hdemandBelow.trans hconcreteTgtBelow⟩

/-- ω-coverability is preserved by an ω-firing.

For every concrete demand below `omegaTgt`, the firing determines a sufficient
concrete demand below `omegaSrc`. Source ω-coverability supplies a reachable
marking covering that demand, and firing monotonicity produces a reachable
marking covering the original target demand.

```text
              OmegaFires t
 omegaSrc ─────────────────▶ omegaTgt
    │                            │
  sound                        sound
```
-/
theorem WeightedNet.omegaCoverableFrom_of_omegaFires
    {m₀ : Marking P} {omegaSrc omegaTgt : OmegaMarking P} {t : T}
    (hsound : net.OmegaCoverableFrom m₀ omegaSrc)
    (hfires : net.OmegaFires omegaSrc t omegaTgt) :
    net.OmegaCoverableFrom m₀ omegaTgt := by
  intro demand hdemand
  have hexec : net.omegaMarkingLTS.MTr omegaSrc [t] omegaTgt :=
    Cslib.LTS.MTr.stepL hfires Cslib.LTS.MTr.refl
  have hsrcBelow : net.weakestPreMarking t demand ≤ omegaSrc :=
    net.weakestPreMarkingSequence_le_of_omegaMTr hexec hdemand
  obtain ⟨hconcreteFires, hdemandBelow⟩ :=
    net.fires_firingResult_cover_of_weakestPreMarking_le t demand le_rfl
  exact coverableFrom_of_concrete_firing_cover
    hsound hsrcBelow hconcreteFires hdemandBelow

end PetriNet
