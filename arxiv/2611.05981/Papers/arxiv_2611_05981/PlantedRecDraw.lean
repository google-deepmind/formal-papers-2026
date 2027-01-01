module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.PlantedRecDefinition
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Independent draws indexed by a block of clauses
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

open Ordinary

variable {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y] [Fintype A]

theorem int_of_bound {f : X → ℝ} {C : ℝ} (μ : Measure X) [IsFiniteMeasure μ]
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ by simpa only [norm_eq_abs] using hb x)

theorem mean_cons (μ : ProbabilityMeasure X) {n : ℕ} {f : (Fin (n + 1) → X) → ℝ}
    {C : ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    mean (replicas (Fin (n + 1)) μ) f =
      mean μ (fun y ↦ mean (replicas (Fin n) μ) fun x ↦ f (Fin.cons y x)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
  have hp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ (μ : Measure X)) 0).symm e
  have he (z : X × (Fin n → X)) : e.symm z = Fin.cons z.1 z.2 := by
    change Fin.insertNth (α := fun _ : Fin (n + 1) ↦ X) 0 z.1 z.2 = _
    rw [Fin.insertNth_zero]
    simp
  refine (hp.integral_comp e.symm.measurableEmbedding f).symm.trans ?_
  refine (integral_prod (fun z ↦ f (e.symm z))
    (int_of_bound _ (hf.comp e.symm.measurable) fun z ↦ hb _)).trans ?_
  simp only [he]
  rfl

theorem rows_preserving (μ : ProbabilityMeasure X) (N d : ℕ) :
    MeasurePreserving (rows N d X).symm
      (replicas (Fin N) (replicas (Fin d) μ) : Measure (Fin N → Fin d → X))
      (replicas (Fin (N * d)) μ : Measure (Fin (N * d) → X)) := by
  have hm : Measurable (rows N d X).symm :=
    Measurable.of_eval fun a ↦ (measurable_pi_apply (finProdFinEquiv.symm a).2).comp
      (measurable_pi_apply (finProdFinEquiv.symm a).1)
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (rows N d X).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j ↦ Set.univ.pi (fun i ↦ s (finProdFinEquiv (j, i)))) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    rw [← Equiv.forall_congr_right finProdFinEquiv]
    simp only [Prod.forall]
    have heq (j : Fin N) (i : Fin d) :
        (rows N d X).symm y (finProdFinEquiv (j, i)) = y j i :=
      congrFun (congrFun ((rows N d X).apply_symm_apply y) j) i
    simp only [heq]
  rw [he, ← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  change (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin d ↦ (μ : Measure X))
    (Set.univ.pi fun j ↦ Set.univ.pi fun i ↦ s (finProdFinEquiv (j, i))) = _
  simp only [Measure.pi_pi]

theorem mean_rows (μ : ProbabilityMeasure X) (N d : ℕ) (f : (Fin N → Fin d → X) → ℝ) :
    mean (replicas (Fin (N * d)) μ) (fun x ↦ f (rows N d X x)) =
      mean (replicas (Fin N) (replicas (Fin d) μ)) f := by
  let e : (Fin N → Fin d → X) ≃ᵐ (Fin (N * d) → X) :=
    ⟨(rows N d X).symm, (rows_preserving μ N d).measurable,
      Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
        measurable_pi_apply (finProdFinEquiv (j, i))⟩
  unfold mean
  rw [← (rows_preserving μ N d).integral_comp e.measurableEmbedding]
  simp only [Equiv.apply_symm_apply]

/-- Randomize a probability distribution using a finite auxiliary draw. -/
@[expose] def mixed (p : CoreLaw.Dist A) (μ : ProbabilityMeasure X) (v : A → X → Y) :
    ProbabilityMeasure Y :=
  ⟨∑ a, ENNReal.ofReal (p.wt a) • (μ.map (v a) : Measure Y), by
    constructor
    simp only [sum_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ p.pos i),
      p.total, ENNReal.ofReal_one]⟩

theorem mean_mixed (p : CoreLaw.Dist A) (μ : ProbabilityMeasure X) {v : A → X → Y}
    (hv : ∀ a, Measurable (v a)) {f : Y → ℝ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ C) :
    mean (mixed p μ v) f = E p (fun a ↦ mean μ (fun x ↦ f (v a x))) := by
  change (∫ y, f y ∂(∑ a, ENNReal.ofReal (p.wt a) • (μ.map (v a) : Measure Y))) = _
  rw [integral_finsetSum_measure, E]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (p.pos _)]
    exact congrArg (p.wt a * ·) (mean_map μ (hv a) hf)
  exact fun _ _ ↦ (int_of_bound _ hf hb).smul_measure ENNReal.ofReal_ne_top

theorem mean_mixed_cont [MetricSpace Y] [BorelSpace Y] [CompactSpace Y] [Nonempty Y]
    (p : CoreLaw.Dist A) (μ : ProbabilityMeasure X) {v : A → X → Y}
    (hv : ∀ a, Measurable (v a)) {f : Y → ℝ} (hf : Continuous f) :
    mean (mixed p μ v) f = E p (fun a ↦ mean μ (fun x ↦ f (v a x))) := by
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.abs.continuousOn
  exact mean_mixed p μ hv hf.measurable (C := |f y|) (fun z ↦ hy (Set.mem_univ z))

theorem mixed_replicas [MetricSpace Y] [BorelSpace Y] [CompactSpace Y] [Nonempty Y]
    (p : CoreLaw.Dist A) (μ : ProbabilityMeasure X) {v : A → X → Y}
    (hv : ∀ a, Measurable (v a)) (n : ℕ) :
    mixed (iid p n) (replicas (Fin n) μ) (fun a x i ↦ v (a i) (x i)) =
      replicas (Fin n) (mixed p μ v) := by
  have he : Tendsto (fun _ : ℕ ↦ mixed (iid p n) (replicas (Fin n) μ)
      (fun a x i ↦ v (a i) (x i))) atTop (𝓝 (replicas (Fin n) (mixed p μ v))) := by
    refine by_products fun f hf ↦ ?_
    have hm (a : Fin n → A) : Measurable (fun x : Fin n → X ↦ fun i ↦ v (a i) (x i)) :=
      Measurable.of_eval fun i ↦ (hv _).comp (measurable_pi_apply i)
    have hc : Continuous (fun y : Fin n → Y ↦ ∏ i, f i (y i)) :=
      continuous_finsetProd _ fun i _ ↦ (hf _).comp (continuous_apply i)
    have hp (a : Fin n → A) :
        mean (replicas (Fin n) μ) (fun x ↦ ∏ i, f i (v (a i) (x i))) =
          ∏ i, mean μ (fun x ↦ f i (v (a i) x)) :=
      mean_prod μ (fun i x ↦ f i (v (a i) x))
    simp only [mean_mixed_cont _ _ hm hc, hp, mean_mixed_cont _ _ hv (hf _)]
    rw [← E_draw_product (fun _ : Fin n ↦ p) (fun i a ↦ mean μ (fun x ↦ f i (v a x)))]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds he

end

end

end Papers.arxiv_2611_05981.PlantedRec
