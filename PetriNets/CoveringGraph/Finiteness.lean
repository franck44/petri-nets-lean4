/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.CoveringGraph.Properties
public import PetriNets.OmegaMarking.Sequence

/-!
# Finiteness of covering-LTS branches

Provides a proof that the covering LTS has no infinite execution.

In a hypothetical infinite execution, the set of `ω`-places can only grow.
Since the net has finitely many places, this set eventually stabilises.
Dickson's lemma then gives an earlier marking that is pointwise at most
a later marking in the stable suffix.

If the inequality were strict, the acceleration rule would force a new
`ω`-place. The two markings are therefore equal. The later node repeats
an ancestor marking and is terminal, contradicting the next step of the
infinite execution.

## References

* W. Reisig, *Understanding Petri Nets: Modeling Techniques, Analysis Methods,
  Case Studies*, Springer, 2013, Chapter 14.
  DOI: 10.1007/978-3-642-33278-4.
-/

@[expose] public section

namespace PetriNet.CoveringGraph

variable {P T : Type*} [FinEnum P]
variable {net : WeightedNet P T}

/-! ## Strict growth introduces a new ω-place -/

/-- Equal endpoint ω-places rule out strict marking growth along an execution. -/
private theorem not_lt_of_omegaPlaces_eq_mTr
    {src tgt : Node P} {labels : List T}
    (hexec : (coveringLTS net).MTr src labels tgt)
    (homega : OmegaMarking.omegaPlaces src.marking =
      OmegaMarking.omegaPlaces tgt.marking) :
    ¬ src.marking < tgt.marking := by
  -- assume strict growth from src to tgt
  intro hlt
  -- two vectors `src.marking < tgt.marking` differ at some place `p`
  obtain ⟨p, hp⟩ := (Pi.lt_def.mp hlt).2
  -- consider two cases for the execution: empty or non-empty list of labels
  -- we need to split the list and isolate the last transition in the non-empty case
  -- so we don't do an induction on the list, but rather a case analysis
  rcases labels.eq_nil_or_concat with rfl | ⟨labels, t, rfl⟩
  · have heq : src = tgt := Cslib.LTS.MTr.nil_eq (coveringLTS net) hexec
    subst tgt
    exact lt_irrefl _ hp
  · rw [List.concat_eq_append, Cslib.LTS.MTr.append_iff] at hexec
    -- we have split the execution into ∃ s, src - labels -> s - t -> tgt
    -- get a concrete predecessor `pred` and the two sub- executions
    obtain ⟨pred, hprefix, hlast⟩ := hexec
    -- convert the last MTr singleton step into a concrete transition
    have htr : (coveringLTS net).Tr pred t tgt := by simpa using hlast
    -- monotonicity and endpoints equality force the last step to preserve ω-places
    have homegaPred : OmegaMarking.omegaPlaces pred.marking =
        OmegaMarking.omegaPlaces tgt.marking := by
      exact omegaPlaces_eq_of_between_mTr hprefix hlast homega
    -- the last step adds no ω-places, so its target is the raw successor
    have htgtRaw : tgt.marking = rawSuccessor net pred.marking t := by
      rw [htr.2.2]
      exact successor_marking_eq_rawSuccessor_of_omegaPlaces_eq pred t
        (by simpa only [htr.2.2] using homegaPred)
    -- because src.marking p < tgt.marking p, the place p is selected for acceleration
    have hselected : p ∈ Node.acceleratedPlaces
        (rawSuccessor net pred.marking t) pred := by
      apply Node.mem_acceleratedPlaces (marking_mem_history_of_mTr hprefix)
      rw [← htgtRaw]
      exact ⟨hlt.le, hp⟩
    -- selection makes p equal to ω at tgt
    have htgtTop : tgt.marking p = ⊤ := by
      rw [htr.2.2]
      exact successor_eq_top_of_mem_acceleratedPlaces pred t hselected
    -- endpoint equality gives ω at src
    have hsrcTop : src.marking p = ⊤ := by
      rw [← OmegaMarking.mem_omegaPlaces, homega, OmegaMarking.mem_omegaPlaces]
      exact htgtTop
    -- if `src.marking p < tgt.marking p`, `src.marking p` cannot be ⊤
    exact ne_top_of_lt hp hsrcTop

/-! ## Absence of infinite executions -/

/-- The covering LTS has no infinite execution.

Dickson's lemma and the strict-growth result yield two positions carrying the
same marking. The earlier marking occurs among the ancestors of the later
node, so that node is not a first occurrence and is terminal, contradicting
the next edge of the infinite execution. -/
theorem no_OmegaExecution
    {nodes : Cslib.ωSequence (Node P)} {labels : Cslib.ωSequence T} :
    ¬ (coveringLTS net).OmegaExecution nodes labels := by
  -- Assume an infinite execution and derive a terminal node with an outgoing
  -- transition.
  intro hexec
  -- Stabilisation of ω-places and Dickson's lemma provide two positions
  -- i < j carrying the same marking.
  obtain ⟨i, j, hij, heq⟩ :=
    OmegaMarking.exists_eq_pair_of_omegaPlaces_mono
      (fun n => (nodes n).marking)
      -- Existing ω-places are preserved along the execution.
      (fun hij => omegaPlaces_mono_of_omegaExecution hexec hij)
      -- On a stable set of ω-places, comparable markings must be equal:
      -- otherwise they would be strictly ordered, which would introduce a
      -- new ω-place.
      (fun hij hle homega => by
        by_contra hne
        exact not_lt_of_omegaPlaces_eq_mTr
          (hexec.extract_mTr hij.le) homega
          (lt_of_le_of_ne hle hne))
  -- The earlier marking is recorded among the ancestors of the later node.
  have hancestor :=
    marking_mem_ancestors_of_omegaExecution hexec hij
  -- Since the current markings at i and j are equal, node j repeats an
  -- ancestor and is not a first occurrence.
  have hnotfirst : ¬ (nodes j).IsFirstOccurrence := by
    simp only [Node.IsFirstOccurrence, not_not]
    rw [← heq]
    exact hancestor
  -- A repeated node is terminal, contradicting the edge at position j of
  -- the assumed infinite execution.
  exact coveringLTS_terminal_of_not_first_occurrence hnotfirst
    (labels j) (nodes (j + 1)) (hexec j)

/-- The sets of ω-places in an infinite coveringLTS execution eventually stabilise. -/
private theorem exists_omegaPlaces_stable_from_of_omegaExecution
    {nodes : Cslib.ωSequence (Node P)} {labels : Cslib.ωSequence T}
    (hexec : (coveringLTS net).OmegaExecution nodes labels) :
    ∃ k, ∀ n, k ≤ n →
      OmegaMarking.omegaPlaces (nodes n).marking =
        OmegaMarking.omegaPlaces (nodes k).marking := by
  -- get the corresponding sequence of ω-markings
  let markings := fun n => (nodes n).marking
  -- monotonicity of ω-places along the sequence of ω-markings
  have hmono : ∀ {i j}, i ≤ j →
      OmegaMarking.omegaPlaces (markings i) ⊆ OmegaMarking.omegaPlaces (markings j) :=
    fun hij => omegaPlaces_mono_of_omegaExecution hexec hij
  exact OmegaMarking.exists_omegaPlaces_stable_from markings hmono

/-- The covering LTS has no infinite execution.
Dickson's lemma and the strict-growth result yield two positions carrying the
same marking. The earlier marking occurs among the ancestors of the later
node, so that node is not a first occurrence and is terminal, contradicting
the next edge of the infinite execution. -/
theorem no_OmegaExecution_v2
    {nodes : Cslib.ωSequence (Node P)} {labels : Cslib.ωSequence T} :
    ¬ (coveringLTS net).OmegaExecution nodes labels := by
  -- assume there is an infinite execution
  intro hexec
  -- get the corresponding sequence of ω-markings
  let markings := fun n : ℕ => (nodes n).marking
  -- choose an index from which the ω-places are constant
  -- omegaplaces stabilise after some index k in the sequence of ω-markings
  obtain ⟨k, hstable⟩ := exists_omegaPlaces_stable_from_of_omegaExecution hexec
  -- apply Dickson's lemma directly to the ω-markings in that suffix
  obtain ⟨i, j, hij, hle⟩ := OmegaMarking.exists_le_pair (fun n => markings (k + n))
  have hij' : k + i < k + j := Nat.add_lt_add_left hij k
  have homega : OmegaMarking.omegaPlaces (markings (k + i)) =
      OmegaMarking.omegaPlaces (markings (k + j)) :=
    (hstable (k + i) (by omega)).trans (hstable (k + j) (by omega)).symm
  rcases lt_or_eq_of_le hle with hlt | heq
  · -- strict growth would add an ω-place
    exact not_lt_of_omegaPlaces_eq_mTr (hexec.extract_mTr hij'.le) homega hlt
  · -- equality makes the later node terminal because it repeats an ancestor
    have hancestor := marking_mem_ancestors_of_omegaExecution hexec hij'
    have hnotfirst : ¬ (nodes (k + j)).IsFirstOccurrence := by
      simp only [Node.IsFirstOccurrence, not_not]
      change (nodes (k + i)).marking = (nodes (k + j)).marking at heq
      rwa [← heq]
    exact coveringLTS_terminal_of_not_first_occurrence hnotfirst
      (labels (k + j)) (nodes (k + j + 1)) (hexec (k + j))

end PetriNet.CoveringGraph
