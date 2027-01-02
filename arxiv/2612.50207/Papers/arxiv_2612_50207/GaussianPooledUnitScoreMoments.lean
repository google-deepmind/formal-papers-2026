/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianResidualAverage
import Mathlib.Tactic

/-! # Pooled leave-one-out scores for the full Euclidean-normalized fit -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory Matrix Filter Real WithLp
open scoped Topology Matrix.Norms.L2Operator

private theorem pooled_abs_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (f m : Fin n → Ω → ℝ) (w : Ω → ℝ)
    (he : ∀ i, MemLp (fun ω ↦ f i ω - m i ω) 2 P)
    (hm : ∀ i, Integrable (fun ω ↦ m i ω - w ω) P)
    {δ : ℝ} (hd : ∀ i, (∫ ω, |m i ω - w ω| ∂P) ≤ δ) :
    Integrable (fun ω ↦ (n:ℝ)⁻¹ * (∑ i, f i ω) - w ω) P ∧
    (∫ ω, |(n:ℝ)⁻¹ * (∑ i, f i ω) - w ω| ∂P) ≤
      √(∫ ω, ((n:ℝ)⁻¹ * ∑ i, (f i ω-m i ω))^2 ∂P) + δ := by
  let A (ω : Ω) := (n:ℝ)⁻¹ * ∑ i, (f i ω - m i ω)
  let B (ω : Ω) := (n:ℝ)⁻¹ * ∑ i, |m i ω - w ω|
  have hA : MemLp A 2 P := (memLp_finsetSum Finset.univ (fun i _ ↦ he i)).const_mul _
  have hAi : Integrable (fun ω ↦ |A ω|) P := (hA.integrable one_le_two).abs
  have hBi : Integrable B P := (integrable_finsetSum Finset.univ (fun i _ ↦ (hm i).abs)).const_mul _
  have hv := variance_nonneg (fun ω ↦ |A ω|) P
  have hA' : MemLp (fun ω ↦ |A ω|) 2 P := hA.abs
  rw [variance_eq_sub hA'] at hv
  have hAm : (∫ ω, |A ω| ∂P) ≤ √(∫ ω, (A ω)^2 ∂P) := by
    apply le_sqrt_of_sq_le
    simpa only [Pi.pow_apply, sq_abs] using sub_nonneg.mp hv
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hdecomp (ω : Ω) : (n:ℝ)⁻¹ * (∑ i, f i ω) - w ω =
      A ω + (n:ℝ)⁻¹ * ∑ i, (m i ω - w ω) := by
    simp only [A, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  constructor
  · simp only [hdecomp]
    exact (hA.integrable one_le_two).add
      ((integrable_finsetSum Finset.univ fun i _ ↦ hm i).const_mul _)
  have ht (ω : Ω) : |(n:ℝ)⁻¹ * (∑ i, f i ω) - w ω| ≤ |A ω| + B ω := by
    rw [hdecomp]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hBm : (∫ ω, B ω ∂P) ≤ δ := by
    dsimp only [B]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hm i).abs]
    calc
      _ ≤ (n:ℝ)⁻¹ * ∑ _i : Fin n, δ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hd i) (by positivity)
      _ = δ := by simp [hn']
  calc
    _ ≤ ∫ ω, |A ω| + B ω ∂P :=
      integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (hAi.add hBi) (.of_forall ht)
    _ = _ := integral_add hAi hBi
    _ ≤ _ := add_le_add hAm hBm

variable {pDim qDim : ℕ → ℕ} {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
local notation "Idx" n => Fin (pDim n) ⊕ Fin (qDim n)

/-- With known means and a deterministic penalty pair, the pooled omitted scores of the
unit directions estimate in L¹ the corresponding full-fit population covariance entry. -/
theorem gaussian_pooledUnitScoreMoments_tendsto_zero
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ g D : ℝ}
    (hx : ∀ n, ℓ ≤ x n) (hy : ∀ n, ℓ ≤ y n) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω |
      g ≤ leadingRidgeGap (dim n) (x n) (y n) (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1))
    (fallback : ∀ n, EuclideanSpace ℝ (Fin (pDim n)) × EuclideanSpace ℝ (Fin (qDim n)))
    (ha : ∀ n, ‖(fallback n).1‖ ≤ 1) (hb : ∀ n, ‖(fallback n).2‖ ≤ 1) (k l : Fin 2) :
    Tendsto (fun n ↦ ∫ ω,
      let r := fun v ↦ R n v ω
      let d := fun i ↦ oneDeletedScoreDirection (dim n) (x n) (y n) (fallback n) r i
      let w := fullScoreDirection (dim n) (x n) (y n) (fallback n) r
      |(n:ℝ)⁻¹ * (∑ i, scoreMomentEntry (d i).1 (d i).2 k l (r i)) -
        scoreCovariance (S n).toBlocks₁₁ (S n).toBlocks₁₂ (S n).toBlocks₂₂
          (ofLp w.1) (ofLp w.2) k l| ∂P n) atTop (𝓝 0) := by
  have he := gaussian_leaveOneOutResidualAverage_tendsto_zero P R S hS hi hlaw dim x y
    hx hy hℓ hσ hM hg hD hd hgap fallback ha hb k l
  have hroot := (Real.continuous_sqrt.tendsto 0).comp he
  simp only [Function.comp_def, Real.sqrt_zero] at hroot
  have hm := gaussian_deletedFullScoreMeanChange_tendsto_zero P R S hS hi hlaw dim x y
    hx hy hℓ hσ hM hg hD hd hgap fallback ha hb
  apply tendsto_order.mpr
  constructor
  · intro t ht
    exact .of_forall fun _ ↦ ht.trans_le (integral_nonneg fun _ ↦ abs_nonneg _)
  intro t ht
  filter_upwards [eventually_gt_atTop (0 : ℕ), hroot.eventually_lt_const (half_pos ht),
    hm (t/2) (half_pos ht)] with n hn hr hg'
  let r (ω : W n) := fun i ↦ R n i ω
  let d i (ω : W n) := oneDeletedScoreDirection (dim n) (x n) (y n) (fallback n) (r ω) i
  let w (ω : W n) := fullScoreDirection (dim n) (x n) (y n) (fallback n) (r ω)
  let m (A : EuclideanSpace ℝ (Fin (pDim n)) × EuclideanSpace ℝ (Fin (qDim n))) :=
    scoreCovariance (S n).toBlocks₁₁ (S n).toBlocks₁₂ (S n).toBlocks₂₂
      (ofLp A.1) (ofLp A.2) k l
  let f i (ω : W n) := scoreMomentEntry (d i ω).1 (d i ω).2 k l (R n i ω)
  have hnorm (i : Fin n) : MemLp (fun ω ↦ f i ω - m (d i ω)) 2 (P n) :=
    (gaussian_deletedResidual_moments (P n) (R n) (S n) (hS n) (hi n) (hlaw n) (hM n)
      (dim n) (x n) (y n) (fallback n) (ha n) (hb n) i i k l).1
  have hR : AEMeasurable r (P n) := .of_eval fun i ↦ (hlaw n i).aemeasurable
  have mw : AEMeasurable w (P n) :=
    (measurable_fullScoreDirection (dim n) (x n) (y n) (fallback n)).comp_aemeasurable hR
  have hd (i : Fin n) : Integrable (fun ω ↦ m (d i ω) - m (w ω)) (P n) := by
    have md : AEMeasurable (d i) (P n) :=
      (measurable_oneDeletedScoreDirection (dim n) (x n) (y n) (fallback n) i).comp_aemeasurable hR
    have hmw (ω : W n) : ‖(w ω).1‖ ≤ 1 ∧ ‖(w ω).2‖ ≤ 1 :=
      blockScoreDirection_norm_le_one (fallback n) _ (ha n) (hb n)
    have hmd (ω : W n) : ‖(d i ω).1‖ ≤ 1 ∧ ‖(d i ω).2‖ ≤ 1 :=
      blockScoreDirection_norm_le_one (fallback n) _ (ha n) (hb n)
    have hmabs := (gaussian_scoreMeanChange_bound (P n) (hS n) (hM n)
      (fun ω ↦ (d i ω).1) (fun ω ↦ (w ω).1) (fun ω ↦ (d i ω).2) (fun ω ↦ (w ω).2)
      md.fst mw.fst md.snd mw.snd (.of_forall fun ω ↦ (hmd ω).1)
      (.of_forall fun ω ↦ (hmw ω).1) (.of_forall fun ω ↦ (hmd ω).2)
      (.of_forall fun ω ↦ (hmw ω).2) k l).1
    have mm : Measurable m := by
      dsimp only [m]
      fin_cases k <;> fin_cases l <;> simp [scoreCovariance, dotProduct, mulVec] <;> fun_prop
    exact (integrable_norm_iff ((mm.comp_aemeasurable md).sub
      (mm.comp_aemeasurable mw)).aestronglyMeasurable).1 hmabs
  have h := (pooled_abs_bound (P n) hn f (fun i ω ↦ m (d i ω)) (fun ω ↦ m (w ω))
    hnorm hd (fun i ↦ (hg' i k l).le)).2
  exact h.trans_lt ((add_lt_add_left hr _).trans_eq (add_halves t))

end Papers.arxiv_2612_50207
