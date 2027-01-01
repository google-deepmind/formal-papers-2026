/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.TwoColoringGeometry
public import Papers.arxiv_2609_32357.ExponentialMaximum
public import Papers.arxiv_2609_32357.Sensitivity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Stable approximation of two-coloring

Definition 4.4 and Proposition 4.6 of arXiv:2609.32357v1 on a finite bipartite graph.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph Set Filter TauCeti
open scoped BigOperators

namespace ShiftColoring

variable {V : Type} [Fintype V] (G : SimpleGraph V) (ord : V ≃ Fin (Fintype.card V))

private theorem measurable_bestScore (v : V) :
    Measurable (fun δ : V → ℝ ↦ bestScore G δ v) := by
  unfold bestScore
  exact (Continuous.finset_sup'_apply _ fun i _ ↦
    (continuous_apply i).sub continuous_const).measurable

private theorem measurableSet_mem_leaders (v r : V) :
    MeasurableSet {δ : V → ℝ | r ∈ leaders G δ v} := by
  by_cases hr : G.Reachable r v
  · convert measurableSet_eq_fun ((measurable_pi_apply r).sub_const (G.dist r v : ℝ))
      (measurable_bestScore G v) using 1
    ext δ
    exact (mem_leaders G δ).trans (and_iff_right hr)
  · have heq : {δ : V → ℝ | r ∈ leaders G δ v} = ∅ := by
      ext δ
      simp only [mem_ofPred_eq, mem_leaders, hr, false_and, mem_empty_iff_false]
    rw [heq]
    exact MeasurableSet.empty

private theorem measurableSet_root_eq (v r : V) :
    MeasurableSet {δ : V → ℝ | root G ord δ v = r} := by
  let A (j : V) := {δ : V → ℝ | j ∈ leaders G δ v}
  have heq : {δ : V → ℝ | root G ord δ v = r} =
      A r ∩ (⋂ j : {j // ord j < ord r}, (A j)ᶜ) := by
    ext δ
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, Subtype.forall, A]
    constructor
    · rintro rfl
      refine ⟨root_mem_leaders G ord δ v, fun j hj hjL ↦ ?_⟩
      exact (not_lt_of_ge (rank_root_le G ord δ hjL)) hj
    · rintro ⟨hr, hmin⟩
      apply ord.injective
      apply le_antisymm (rank_root_le G ord δ hr)
      by_contra! hlt
      exact hmin _ hlt (root_mem_leaders G ord δ v)
  rw [heq]
  exact (measurableSet_mem_leaders G v r).inter <|
    MeasurableSet.iInter fun j ↦ (measurableSet_mem_leaders G v j).compl

theorem measurable_color_at (v : V) : Measurable (fun δ : V → ℝ ↦ color G ord δ v) := by
  intro S _
  have heq : (fun δ : V → ℝ ↦ color G ord δ v) ⁻¹' S =
      ⋃ r : {r : V // decide (G.dist r v % 2 = 1) ∈ S},
        {δ : V → ℝ | root G ord δ v = r} := by
    ext δ
    change decide (G.dist (root G ord δ v) v % 2 = 1) ∈ S ↔
      δ ∈ ⋃ r : {r : V // decide (G.dist r v % 2 = 1) ∈ S},
        {δ : V → ℝ | root G ord δ v = r}
    simp only [mem_iUnion, mem_ofPred_eq, Subtype.exists]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hr, he⟩ ↦ he ▸ hr⟩
  rw [heq]
  exact MeasurableSet.iUnion fun r ↦ measurableSet_root_eq G ord v r

/-- The assignment returned from a fixed vector of exponential shifts. -/
@[expose] def sampleColor (δ : V → ℝ) : HammingAssignment V :=
  Hamming.toHamming (color G ord δ)

theorem measurable_sampleColor : Measurable (sampleColor G ord) := by
  classical
  exact (measurable_of_countable Hamming.toHamming).comp
    (measurable_pi_iff.mpr (measurable_color_at G ord))

/-- Run exponential-shift clustering and color each vertex by its root-distance parity. -/
def coloringLaw {β : ℝ} (hβ : 0 < β) : OutputLaw V := by
  let : IsProbabilityMeasure (expShiftLaw V β) := expShiftLaw_isProbabilityMeasure V hβ
  exact OutputLaw.ofProbabilityMeasure ⟨(expShiftLaw V β).map (sampleColor G ord), inferInstance⟩

theorem measure_coloringLaw {β : ℝ} (hβ : 0 < β) :
    (coloringLaw G ord hβ).measure = (expShiftLaw V β).map (sampleColor G ord) := by
  unfold coloringLaw
  exact OutputLaw.measure_ofProbabilityMeasure _

/-- A fixed edge of a bipartite graph is monochromatic with probability at most the rate. -/
theorem monochromatic_probability_le {β : ℝ} (hβ : 0 < β)
    (f : V → Bool) (hf : ∀ ⦃u v⦄, G.Adj u v → f u ≠ f v)
    {u v : V} (ha : G.Adj u v) :
    (expShiftLaw V β).real {δ | color G ord δ u = color G ord δ v} ≤ β := by
  let s := candidates G u
  let d : s → ℝ := fun r ↦ pairDistance G u v r
  let p : (V → ℝ) → (s → ℝ) := fun δ i ↦ δ i
  let : IsProbabilityMeasure (expShiftLaw V β) := expShiftLaw_isProbabilityMeasure V hβ
  have hs : 2 ≤ Fintype.card s := by
    rw [Fintype.card_coe]
    exact Finset.one_lt_card.mpr
      ⟨u, (mem_candidates G).mpr (Reachable.refl _), v,
        (mem_candidates G).mpr ha.symm.reachable, ha.ne⟩
  have hsub : {δ | color G ord δ u = color G ord δ v} ⊆ p ⁻¹' smallShiftGap d 1 := by
    intro δ hδ
    exact smallShiftGap_of_root_ne G ord δ ha (fun hroot ↦
      color_ne_of_same_root G ord δ f hf ha hroot hδ)
  have hp : MeasurePreserving p (expShiftLaw V β) (expShiftLaw s β) :=
    measurePreserving_restrict_expShiftLaw hβ s
  calc
    _ ≤ (expShiftLaw V β).real (p ⁻¹' smallShiftGap d 1) := measureReal_mono hsub
    _ = (expShiftLaw s β).real (smallShiftGap d 1) :=
      hp.measureReal_preimage (measurableSet_smallShiftGap d 1).nullMeasurableSet
    _ ≤ _ := by simpa only [mul_one] using expShiftLaw_smallShiftGap_le_mul hs hβ d 1 zero_le_one

/-- An undirected edge is violated when its endpoints have the same color. -/
def violates (x : V → Bool) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v ↦ x u = x v, fun _ _ ↦ propext eq_comm⟩

omit [Fintype V] in
/-- Whether the edge is monochromatic is decidable. -/
instance (x : V → Bool) (e : Sym2 V) : Decidable (violates x e) :=
  Classical.propDecidable _

omit [Fintype V] in
@[simp]
theorem violates_mk (x : V → Bool) (u v : V) :
    violates x s(u, v) ↔ x u = x v := Iff.rfl

private theorem measurableSet_violates (e : Sym2 V) :
    MeasurableSet {δ | violates (color G ord δ) e} := by
  induction e with
  | h u v =>
    simp only [violates_mk]
    exact measurableSet_eq_fun (measurable_color_at G ord u) (measurable_color_at G ord v)

variable [DecidableRel G.Adj]

/-- The expected number of monochromatic edges is at most a rate-sized fraction of the edges. -/
theorem expected_violations_le {β : ℝ} (hβ : 0 < β)
    (f : V → Bool) (hf : ∀ ⦃u v⦄, G.Adj u v → f u ≠ f v) :
    (∫ δ, ((G.edgeFinset.filter (fun e ↦ violates (color G ord δ) e)).card : ℝ)
      ∂expShiftLaw V β) ≤ β * G.edgeFinset.card := by
  classical
  let P := expShiftLaw V β
  let : IsProbabilityMeasure P := expShiftLaw_isProbabilityMeasure V hβ
  have hsum (δ : V → ℝ) :
      ((G.edgeFinset.filter (fun e ↦ violates (color G ord δ) e)).card : ℝ) =
      ∑ e ∈ G.edgeFinset, {δ' | violates (color G ord δ') e}.indicator (fun _ ↦ (1 : ℝ)) δ := by
    simp only [indicator_apply, mem_ofPred_eq, Finset.sum_boole]
  simp_rw [hsum]
  rw [integral_finsetSum G.edgeFinset (fun e _ ↦ (integrable_const _).indicator
    (measurableSet_violates G ord e))]
  simp only [integral_indicator (measurableSet_violates G ord _), setIntegral_const,
    smul_eq_mul, mul_one]
  calc
    _ ≤ ∑ _ ∈ G.edgeFinset, β := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      induction e with
      | h u v =>
        have ha : G.Adj u v := G.mem_edgeFinset.mp he
        simpa only [violates_mk] using monochromatic_probability_le G ord hβ f hf ha
    _ = _ := by simp [mul_comm]

end ShiftColoring

end

end

end Papers.arxiv_2609_32357
