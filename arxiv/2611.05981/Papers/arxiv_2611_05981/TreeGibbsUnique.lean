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


public import Papers.arxiv_2611_05981.TreeGibbsRecursion

/-!
# Identification of the recursive pair law

The law of the pair in Definition 6.1 satisfies every clause of `OrdinaryTreeLaw`, for each
law `P` of the boundary weights on `(0,1)`. By uniqueness it is the pair law produced by the
recursion of Definition 6.3.
-/

namespace Papers.arxiv_2611_05981.TreeGibbs

public section

noncomputable section

open Finset PoissonTree TreeUpdate Weak MeasureTheory Measure ProbabilityTheory Ordinary Pinning
  LocalLaw
open scoped NNReal ENNReal

variable {d N : ℕ} {D : ℝ≥0} {P : ProbabilityMeasure BitProb} {r : ℕ} {f : Observation → ℝ}

section Boundary

variable {ω : Marked d} {p : Node d → BitProb}

theorem fiber_zero {T : Finset (Node d)} (hT : T ∈ whole ω 0) :
    fiber ω 0 (edge ω 0 T) = {T} := by
  have hg : generation ω 0 = {[]} := rfl
  rw [whole_zero] at hT
  ext U
  simp only [fiber, mem_filter, whole_zero, edge_eq, hg, mem_singleton, forall_eq, mem_insert]
    at hT ⊢
  constructor
  · rintro ⟨rfl | rfl, hU⟩ <;> rcases hT with rfl | rfl <;> simp_all
  · rintro rfl
    exact ⟨hT, Iff.rfl⟩

theorem look_zero (hp : (p [] : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {T : Finset (Node d)}
    (hT : T ∈ whole ω 0) : look ω p 0 T = (p [], if [] ∈ T then 1 else 0) := by
  refine Prod.ext (Subtype.ext (quot_zero ω p)) (Subtype.ext ?_)
  change quot ω p 0 (fiber ω 0 (edge ω 0 T)) = _
  rw [fiber_zero hT, quot, total, sum_singleton, sum_filter, sum_singleton, dens_zero]
  by_cases h : [] ∈ T
  · simp [h, signed, hp.1.ne']
  · simp [h]

end Boundary

/-- At depth zero the boundary reveals the root bit, which is Bernoulli of the weight. -/
theorem gibbs_boundary (hP : Proper P) (hf : Continuous f) :
    mean (gibbsPair d D P 0) f = mean P (bernoulli f) := by
  have hm : MeasurePreserving (fun s : Weighted d ↦ s.2 []) (experiment d D P)
      (P : Measure BitProb) :=
    (measurePreserving_eval_infinitePi (fun _ : Node d ↦ (P : Measure BitProb)) []).comp
      measurePreserving_snd
  have hb : mean P (bernoulli f) = ∫ s, bernoulli f (s.2 []) ∂experiment d D P := by
    rw [mean, ← hm.map_eq]
    exact integral_map hm.measurable.aemeasurable
      (continuous_bernoulli hf).measurable.aestronglyMeasurable
  rw [mean_gibbs hf, hb]
  refine integral_congr_ae ((weights_ae hP).mono fun s hs ↦ ?_)
  have h1 : total s.1 s.2 0 (whole s.1 0) = 1 := total_zero _ _
  have hz : partition s.1 s.2 0 ≠ 0 := by rw [partition_total, h1]; exact one_ne_zero
  have he : (∅ : Finset (Node d)) ∈ whole s.1 0 := empty_mem_powerset _
  have hr : ({[]} : Finset (Node d)) ∈ whole s.1 0 := by simp [whole_zero]
  simp only
  rw [mean_given hz, whole_zero, sum_pair (singleton_ne_empty _).symm, look_zero (hs _) he,
    look_zero (hs _) hr, share, share, h1, dens_zero, dens_zero, bernoulli]
  simp [signed, add_comm]

section Step

variable {μ : ProbabilityMeasure Observation}

theorem tilt_integrable (h : ∀ N, Balance (starLaw μ d N) (mass pre) (mass post))
    (hf : Continuous f) (N : ℕ) :
    Integrable (tilt f) (starLaw μ d N : Measure (Star Observation d N)) := by
  obtain ⟨_, _, hb⟩ := bounded hf
  exact (h N).weighted (output_score hf hb)

theorem ordinary_abs (h : ∀ N, Balance (starLaw μ d N) (mass pre) (mass post))
    (hf : Continuous f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (N : ℕ) : |ordinaryAt μ d N f| ≤ C := by
  calc
    |ordinaryAt μ d N f| ≤ ∫ z, |tilt f z| ∂(starLaw μ d N : Measure (Star Observation d N)) :=
      abs_integral_le_integral_abs
    _ ≤ ∫ z, mass post z / mass pre z * C
        ∂(starLaw μ d N : Measure (Star Observation d N)) := by
      refine integral_mono (tilt_integrable h hf N).abs ((h N).finite.mul_const C) fun z ↦ ?_
      have h0 := div_nonneg ((h N).bp z) ((h N).ap z)
      simp only [tilt, abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (hb _) h0
    _ = C := by
      rw [integral_mul_const]
      exact (congrArg (· * C) (h N).total).trans (one_mul C)

theorem update_shift (h : ∀ N, Balance (starLaw μ d N) (mass pre) (mass post))
    (hf : Continuous f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    update μ d D (fun x ↦ f x + C) = update μ d D f + C := by
  have ho (N : ℕ) : ordinaryAt μ d N (fun x ↦ f x + C) = ordinaryAt μ d N f + C := by
    have hs := integral_add (tilt_integrable h hf N) ((h N).finite.mul_const C)
    rw [integral_mul_const, show (∫ z, mass post z / mass pre z
      ∂(starLaw μ d N : Measure (Star Observation d N))) = 1 from (h N).total, one_mul] at hs
    exact (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ mul_add _ _ _)).trans hs
  have hn := pois_nonneg D.coe_nonneg
  have hs : Summable fun N ↦ pois D N * ordinaryAt μ d N f := by
    refine .of_norm_bounded ((pois_total D).summable.mul_right C) fun N ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn N)]
    exact mul_le_mul_of_nonneg_left (ordinary_abs h hf hb N) (hn N)
  simp only [update, ho, mul_add]
  rw [hs.tsum_add ((pois_total D).summable.mul_right C), tsum_mul_right, (pois_total D).tsum_eq,
    one_mul]

end Step

theorem gibbs_step_pos (hd : 0 < d) (hP : Proper P) (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) :
    mean (gibbsPair d D P (r + 1)) f = update (gibbsPair d D P r) d D f := by
  have hb := fun N ↦ gibbs_balance (D := D) (r := r) hd hP N
  rw [mean_lintegral _ hf.measurable h0, step_lintegral hd hP hf h0, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun N ↦ ?_
    rw [ENNReal.toReal_mul, ← mean_lintegral _ (tilt_measurable hf) (tilt_nonneg h0),
      pois_eq D.coe_nonneg]
    rfl
  · exact fun N ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
      (tilt_integrable hb hf N).lintegral_lt_top.ne

/-- The Gibbs pair laws satisfy the update of Definition 6.3. -/
theorem gibbs_step (hd : 0 < d) (hP : Proper P) (hf : Continuous f) :
    mean (gibbsPair d D P (r + 1)) f = update (gibbsPair d D P r) d D f := by
  obtain ⟨C, _, hb⟩ := bounded hf
  have hc : Continuous fun x ↦ f x + C := hf.add continuous_const
  have h := gibbs_step_pos (D := D) (r := r) hd hP hc
    fun x ↦ neg_le_iff_add_nonneg.mp (abs_le.mp (hb x)).1
  rw [mean_add _ hf continuous_const, mean_const,
    update_shift (fun N ↦ gibbs_balance hd hP N) hf hb] at h
  exact add_right_cancel h

/-- The law of the pair in Definition 6.1 is an ordinary tree law, for every law `P` of the
boundary weights on the open unit interval. -/
theorem gibbs_tree (hd : 0 < d) (hP : Proper P) :
    OrdinaryTreeLaw d D P (gibbsPair d D P) :=
  ⟨fun _ hf ↦ gibbs_boundary hP hf, fun _ _ hf ↦ gibbs_step hd hP hf,
    fun _ ↦ gibbs_proper hd hP, fun _ ↦ gibbs_calibrated hd hP,
    fun _ N ↦ gibbs_balance hd hP N⟩

/-- The recursion of Definition 6.3 computes the law of the pair in Definition 6.1. -/
theorem recursion_gibbs (hd : 0 < d) (hP : Proper P) {ν : ℕ → ProbabilityMeasure Observation}
    (h : OrdinaryTreeLaw d D P ν) (r : ℕ) : ν r = gibbsPair d D P r :=
  congrFun (h.unique (gibbs_tree hd hP)) r

end

end

end Papers.arxiv_2611_05981.TreeGibbs
