/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo A. Gomes,
   "Quantifying and minimizing collision intensity in stationary crowd flow", arXiv:2611.07837
   (v2), https://arxiv.org/abs/2611.07837. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_07837.BDCompactness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Temam-Strang Split, Lipschitz Estimate, and `L¹` Tail Bound

Splits `smooth_temam_strang_identity` at `t = 1 - ε` (`ε ∈ (0, 1/2]`) into the smooth/Lipschitz
part `temamMain` (defined in the `z`-variable on all of `ℝ²`, hence `closure U`) and the singular
tail `temamTail` with `L¹(U)` norm bounded by `C₀ * ε * ∫_U ‖symmVelGrad w z‖`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix
  Matrix.Norms.Frobenius NNReal Real Topology

namespace Papers.arxiv_2611_07837

private def pd (k : Fin 2) (f : R2 → ℝ) (z : R2) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single k 1)

private lemma symmVelGrad_eq_pd {w : R2 → R2} (hw : ContDiff ℝ ∞ w) (a b : Fin 2) (z : R2) :
    symmVelGrad w z a b = (1 / 2 : ℝ) * (pd b (fun u ↦ w u a) z + pd a (fun u ↦ w u b) z) := by
  have hfd_p : ∀ p q : Fin 2,
      (fderiv ℝ w z (EuclideanSpace.single q 1)) p = pd q (fun u ↦ w u p) z := by
    intro p q
    have hd : DifferentiableAt ℝ w z := hw.differentiable (by simp) z
    have hcmp := ((EuclideanSpace.proj (𝕜 := ℝ) p).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
    change _ = fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) p) ∘ w) z (EuclideanSpace.single q 1)
    rw [hcmp]; rfl
  rw [symmVelGrad_apply, fderivMatrix_apply, fderivMatrix_apply, hfd_p a b, hfd_p b a]

/-! ### 3. Split at `t = 1 - ε`, Lipschitz Bound, and `L¹` Tail Estimate -/

/-- The smooth/compact part of the cancelled Temam–Strang representation on `U`, written in the
`z`-variable so it is manifestly well-defined and Lipschitz on all of `ℝ²` (hence `closure U`). -/
def temamMain (U : Set R2) (η : R2 → ℝ) (ε : ℝ) (w : R2 → R2) (x : R2) : R2 :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    (∫ y in U, w y i * (3 * η y - ∑ j : Fin 2, (x j - y j) *
        fderiv ℝ η y (EuclideanSpace.single j 1))) -
    2 * (∫ y in U, η y * ∑ k : Fin 2, (x k - y k) * symmVelGrad w y i k) +
    ∫ t in (0 : ℝ)..(1 - ε), ∫ z in U,
      ((1 - t)⁻¹) ^ 4 *
        fderiv ℝ η ((1 - t)⁻¹ • (z - t • x)) (EuclideanSpace.single i 1) *
        ∑ j : Fin 2, ∑ k : Fin 2, (x j - z j) * (x k - z k) * symmVelGrad w z j k

/-- The singular tail part (`t ∈ [1 - ε, 1]`) of the cancelled Temam–Strang representation. -/
def temamTail (η : R2 → ℝ) (ε : ℝ) (w : R2 → R2) (x : R2) : R2 :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    ∫ t in (1 - ε)..1, ∫ y : R2,
      fderiv ℝ η y (EuclideanSpace.single i 1) *
        ∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
          symmVelGrad w ((1 - t) • y + t • x) j k

/-- Elementary affine change of variables on `ℝ²`: `∫ y, f (a • y + b) = |a|⁻² * ∫ z, f z`. -/
private lemma integral_comp_affine_R2 (f : R2 → ℝ) {a : ℝ} (_ha : a ≠ 0) (b : R2) :
    ∫ y : R2, f (a • y + b) = a⁻¹ ^ 2 * ∫ z : R2, f z := by
  have h1 : ∫ y : R2, f (a • y + b) = ∫ y : R2, f (b + a • y) :=
    integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [add_comm])
  have h2 : ∫ y : R2, f (b + a • y) = |a⁻¹ ^ 2| • ∫ z : R2, f (b + z) := by
    have hsm := MeasureTheory.Measure.integral_comp_smul volume (fun z : R2 ↦ f (b + z)) a
    have hfin : Module.finrank ℝ R2 = 2 := by simp [R2]
    rw [hfin] at hsm
    rw [hsm, inv_pow]
  rw [h1, h2, integral_add_left_eq_self f b, smul_eq_mul,
    abs_of_nonneg (sq_nonneg a⁻¹)]

/-- Entrywise bound by the Frobenius norm: `|A j k| ≤ ‖A‖`. -/
private lemma abs_entry_le_frobenius (A : Matrix (Fin 2) (Fin 2) ℝ) (j k : Fin 2) :
    |A j k| ≤ ‖A‖ := by
  have hsq : |A j k| ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, sq_abs]
    have hnn : 0 ≤ ∑ p : Fin 2, ∑ q : Fin 2, ‖A p q‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ by positivity
    rw [show (∑ p : Fin 2, ∑ q : Fin 2, ‖A p q‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      Real.sqrt (∑ p : Fin 2, ∑ q : Fin 2, ‖A p q‖ ^ (2 : ℝ)) from
        (Real.sqrt_eq_rpow _).symm, Real.sq_sqrt hnn]
    simp_rw [Real.rpow_two]
    calc A j k ^ 2 = ‖A j k‖ ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ q : Fin 2, ‖A j q‖ ^ 2 :=
          Finset.single_le_sum (f := fun q ↦ ‖A j q‖ ^ 2)
            (fun q _ ↦ sq_nonneg _) (Finset.mem_univ k)
      _ ≤ ∑ p : Fin 2, ∑ q : Fin 2, ‖A p q‖ ^ 2 :=
          Finset.single_le_sum (f := fun p ↦ ∑ q : Fin 2, ‖A p q‖ ^ 2)
            (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ sq_nonneg _) (Finset.mem_univ j)
  exact le_of_sq_le_sq hsq (norm_nonneg A)

/-- For a star-shaped domain `U`, normalized bump `η ∈ C_c^∞(closedBall x₀ (ρ / 2))`,
`ε ∈ (0, 1/2]`, and smooth `w : ℝ² → ℝ²`, `w x i = temamMain U η ε w x i + temamTail η ε w x i`
for every `x ∈ U`. -/
theorem smooth_temam_strang_split {U : Set R2} {x₀ : R2} {ρ ε : ℝ}
    (hU : IsStarShapedWrtBall U x₀ ρ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {η : R2 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη_supp : tsupport η ⊆ Metric.closedBall x₀ (ρ / 2)) (hη_int : ∫ y : R2, η y = 1)
    {w : R2 → R2} (hw : ContDiff ℝ ∞ w) {x : R2} (hx : x ∈ U) (i : Fin 2) :
    w x i = temamMain U η ε w x i + temamTail η ε w x i := by
  have hid := smooth_temam_strang_identity hw hη hηc hη_int x i
  have hcomp_cd : ∀ a : Fin 2, ContDiff ℝ ∞ (fun u : R2 ↦ w u a) := fun a ↦
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff (n := ∞) |>.comp hw
  have hpd_cd : ∀ a b : Fin 2, ContDiff ℝ ∞ (pd b (fun u : R2 ↦ w u a)) := fun a b ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).contDiff (n := ∞) |>.comp
      ((hcomp_cd a).fderiv_right (by simp))
  have hE_cd : ∀ a b : Fin 2, ContDiff ℝ ∞ (fun z ↦ symmVelGrad w z a b) := by
    intro a b
    have heq : (fun z ↦ symmVelGrad w z a b) =
        fun z ↦ (1 / 2 : ℝ) * (pd b (fun u ↦ w u a) z + pd a (fun u ↦ w u b) z) :=
      funext (symmVelGrad_eq_pd hw a b)
    rw [heq]; exact contDiff_const.mul ((hpd_cd a b).add (hpd_cd b a))
  have hpdη_cd : ∀ j : Fin 2, ContDiff ℝ ∞ (pd j η) := fun j ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff (n := ∞) |>.comp
      (hη.fderiv_right (by simp))
  have hpdη_sub : ∀ j : Fin 2, ∀ y ∉ Metric.closedBall x₀ (ρ / 2), pd j η y = 0 := by
    intro j y hy
    have hnot : y ∉ tsupport η := fun h ↦ hy (hη_supp h)
    have hf0 : fderiv ℝ η y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_fderiv_subset ℝ h)
    simp [pd, hf0]
  have hη_sub : ∀ y ∉ U, η y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (hU.closedBall_subset
      (Metric.closedBall_subset_closedBall (by linarith [hU.pos_radius]) (hη_supp h)))
  have hpdη_U : ∀ j : Fin 2, ∀ y ∉ U, pd j η y = 0 := fun j y hy ↦
    hpdη_sub j y fun h ↦ hy (hU.closedBall_subset
      (Metric.closedBall_subset_closedBall (by linarith [hU.pos_radius]) h))
  -- Restrict the first two integrals from `ℝ²` to `U`.
  have hT1 : ∫ y : R2, w y i * (3 * η y - ∑ j : Fin 2, (x j - y j) *
        fderiv ℝ η y (EuclideanSpace.single j 1)) =
      ∫ y in U, w y i * (3 * η y - ∑ j : Fin 2, (x j - y j) *
        fderiv ℝ η y (EuclideanSpace.single j 1)) := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      simp [hη_sub y hy, show fderiv ℝ η y (EuclideanSpace.single 0 1) = 0 from hpdη_U 0 y hy,
        show fderiv ℝ η y (EuclideanSpace.single 1 1) = 0 from hpdη_U 1 y hy]
  have hT2 : ∫ y : R2, η y * ∑ k : Fin 2, (x k - y k) * symmVelGrad w y i k =
      ∫ y in U, η y * ∑ k : Fin 2, (x k - y k) * symmVelGrad w y i k := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [hη_sub y hy]
  -- Split the `t ∈ [0, 1]` integral at `1 - ε`.
  let G : ℝ → R2 → ℝ := fun t y ↦
    fderiv ℝ η y (EuclideanSpace.single i 1) *
      ∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
        symmVelGrad w ((1 - t) • y + t • x) j k
  have hG_cont : Continuous (fun p : ℝ × R2 ↦ G p.1 p.2) := by
    have hseg : Continuous (fun p : ℝ × R2 ↦ (1 - p.1) • p.2 + p.1 • x) := by fun_prop
    have hc : ∀ j k : Fin 2, Continuous (fun p : ℝ × R2 ↦
        (x j - p.2 j) * (x k - p.2 k) * symmVelGrad w ((1 - p.1) • p.2 + p.1 • x) j k) :=
      fun j k ↦
        ((continuous_const.sub
            ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd)).mul
          (continuous_const.sub
            ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd))).mul
          ((hE_cd j k).continuous.comp hseg)
    have hsum : Continuous (fun p : ℝ × R2 ↦
        ∑ j : Fin 2, ∑ k : Fin 2, (x j - p.2 j) * (x k - p.2 k) *
          symmVelGrad w ((1 - p.1) • p.2 + p.1 • x) j k) := by
      simp only [Fin.sum_univ_two]
      exact ((hc 0 0).add (hc 0 1)).add ((hc 1 0).add (hc 1 1))
    exact ((hpdη_cd i).continuous.comp continuous_snd).mul hsum
  have hG_0 : ∀ t y, y ∉ tsupport η → G t y = 0 := fun t y hy ↦ by
    have hf0 : fderiv ℝ η y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (tsupport_fderiv_subset ℝ h)
    simp [G, hf0]
  have hG_t_cont : Continuous (fun t : ℝ ↦ ∫ y : R2, G t y) := by
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    let M : ℝ := max (|t₀| + 1) 1
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).prod hηc
      |>.exists_bound_of_continuousOn hG_cont.continuousOn
    refine continuousAt_of_dominated
      (bound := fun y ↦ B * (tsupport η).indicator (fun _ ↦ (1 : ℝ)) y)
      (Eventually.of_forall fun t ↦
        (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by
        have hnhds : Icc (-M) M ∈ 𝓝 t₀ := Icc_mem_nhds
          (by dsimp only [M]; linarith [neg_abs_le t₀, le_max_left (|t₀| + 1) 1])
          (by dsimp only [M]; linarith [le_abs_self t₀, le_max_left (|t₀| + 1) 1])
        filter_upwards [hnhds] with t ht
        refine ae_of_all _ fun y ↦ ?_
        by_cases hy : y ∈ tsupport η
        · simp only [Set.indicator_of_mem hy, mul_one]; exact hB (t, y) ⟨ht, hy⟩
        · simp [Set.indicator_of_notMem hy, hG_0 t y hy])
      (((integrableOn_const (C := (1 : ℝ)) hηc.measure_lt_top.ne).integrable_indicator
        hηc.measurableSet).const_mul B)
      (ae_of_all _ fun y ↦ (hG_cont.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have hsplit_t : ∫ t in (0 : ℝ)..1, ∫ y : R2, G t y =
      (∫ t in (0 : ℝ)..(1 - ε), ∫ y : R2, G t y) + ∫ t in (1 - ε)..1, ∫ y : R2, G t y :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hG_t_cont.intervalIntegrable 0 (1 - ε)) (hG_t_cont.intervalIntegrable (1 - ε) 1)).symm
  -- Change variables `z = (1 - t) • y + t • x` on `t ∈ [0, 1 - ε]`.
  have hcov : ∫ t in (0 : ℝ)..(1 - ε), ∫ y : R2, G t y =
      ∫ t in (0 : ℝ)..(1 - ε), ∫ z in U,
        ((1 - t)⁻¹) ^ 4 *
          fderiv ℝ η ((1 - t)⁻¹ • (z - t • x)) (EuclideanSpace.single i 1) *
          ∑ j : Fin 2, ∑ k : Fin 2, (x j - z j) * (x k - z k) * symmVelGrad w z j k := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 1 - ε)] at ht
    have hs_pos : 0 < 1 - t := by linarith [ht.2]
    let H : R2 → ℝ := fun z ↦
      ((1 - t)⁻¹) ^ 2 *
        fderiv ℝ η ((1 - t)⁻¹ • (z - t • x)) (EuclideanSpace.single i 1) *
        ∑ j : Fin 2, ∑ k : Fin 2, (x j - z j) * (x k - z k) * symmVelGrad w z j k
    have hGH : ∀ y : R2, G t y = H ((1 - t) • y + t • x) := by
      intro y
      have hy_eq : (1 - t)⁻¹ • (((1 - t) • y + t • x) - t • x) = y := by
        simp [smul_smul, inv_mul_cancel₀ hs_pos.ne']
      have hdiff_eq : ∀ j : Fin 2, x j - ((1 - t) • y + t • x) j = (1 - t) * (x j - y j) := by
        intro j; simp [PiLp.add_apply, PiLp.smul_apply]; ring
      dsimp only [G, H]
      rw [hy_eq]
      simp_rw [hdiff_eq]
      have hfactor : ∑ j : Fin 2, ∑ k : Fin 2,
            ((1 - t) * (x j - y j)) * ((1 - t) * (x k - y k)) *
              symmVelGrad w ((1 - t) • y + t • x) j k =
          (1 - t) ^ 2 * ∑ j : Fin 2, ∑ k : Fin 2,
            (x j - y j) * (x k - y k) * symmVelGrad w ((1 - t) • y + t • x) j k := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfactor]
      have hcancel : (1 - t)⁻¹ ^ 2 * (1 - t) ^ 2 = 1 := by field_simp
      calc fderiv ℝ η y (EuclideanSpace.single i 1) *
              ∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
                symmVelGrad w ((1 - t) • y + t • x) j k
          = ((1 - t)⁻¹ ^ 2 * (1 - t) ^ 2) * (fderiv ℝ η y (EuclideanSpace.single i 1) *
              ∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
                symmVelGrad w ((1 - t) • y + t • x) j k) := by rw [hcancel, one_mul]
        _ = _ := by ring
    calc ∫ y : R2, G t y = ∫ y : R2, H ((1 - t) • y + t • x) :=
          integral_congr_ae (ae_of_all _ hGH)
      _ = (1 - t)⁻¹ ^ 2 * ∫ z : R2, H z := integral_comp_affine_R2 H hs_pos.ne' (t • x)
      _ = ∫ z : R2, (1 - t)⁻¹ ^ 2 * H z := (integral_const_mul _ _).symm
      _ = ∫ z in U, (1 - t)⁻¹ ^ 2 * H z := by
          symm
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
          have hnot_ball : (1 - t)⁻¹ • (z - t • x) ∉ Metric.closedBall x₀ (ρ / 2) := by
            intro hmem
            have hseg_mem := hU.segment_mem x hx _
              (Metric.closedBall_subset_closedBall (by linarith [hU.pos_radius]) hmem)
              t ⟨ht.1, by linarith [ht.2]⟩
            have hzeq : (1 - t) • ((1 - t)⁻¹ • (z - t • x)) + t • x = z := by
              rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]; abel
            exact hz (hzeq ▸ hseg_mem)
          have hf0 : fderiv ℝ η ((1 - t)⁻¹ • (z - t • x)) (EuclideanSpace.single i 1) = 0 :=
            hpdη_sub i _ hnot_ball
          simp [H, hf0]
      _ = ∫ z in U, ((1 - t)⁻¹) ^ 4 *
            fderiv ℝ η ((1 - t)⁻¹ • (z - t • x)) (EuclideanSpace.single i 1) *
            ∑ j : Fin 2, ∑ k : Fin 2, (x j - z j) * (x k - z k) * symmVelGrad w z j k := by
          refine setIntegral_congr_fun hU.isOpen.measurableSet fun z _ ↦ by dsimp only [H]; ring
  rw [hid, hT1, hT2, hsplit_t, hcov]
  dsimp only [temamMain, temamTail]
  ring

/-- Vector form of `smooth_temam_strang_split`: `w x = temamMain U η ε w x + temamTail η ε w x`. -/
theorem smooth_temam_strang_split_vec {U : Set R2} {x₀ : R2} {ρ ε : ℝ}
    (hU : IsStarShapedWrtBall U x₀ ρ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {η : R2 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη_supp : tsupport η ⊆ Metric.closedBall x₀ (ρ / 2)) (hη_int : ∫ y : R2, η y = 1)
    {w : R2 → R2} (hw : ContDiff ℝ ∞ w) {x : R2} (hx : x ∈ U) :
    w x = temamMain U η ε w x + temamTail η ε w x := by
  ext i
  exact smooth_temam_strang_split hU hε0 hε1 hη hηc hη_supp hη_int hw hx i


private lemma abs_coord_le_norm (v : R2) (j : Fin 2) : |v j| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j

private lemma r2_norm_le_sum_abs (v : R2) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), sq_abs (v 0), sq_abs (v 1)]

private lemma sum_abs_frobenius_le (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ∑ j : Fin 2, ∑ k : Fin 2, |A j k| ≤ 4 * ‖A‖ := by
  simp only [Fin.sum_univ_two]
  linarith [abs_entry_le_frobenius A 0 0, abs_entry_le_frobenius A 0 1,
    abs_entry_le_frobenius A 1 0, abs_entry_le_frobenius A 1 1]

private lemma lin_sum_abs_le {x z : R2} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ j : Fin 2, |x j - z j| ≤ D) (A : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    |∑ k : Fin 2, (x k - z k) * A i k| ≤ 2 * D * ‖A‖ := by
  have hk : ∀ k : Fin 2, |(x k - z k) * A i k| ≤ D * ‖A‖ := fun k ↦ by
    rw [abs_mul]
    exact mul_le_mul (h k) (abs_entry_le_frobenius A i k) (abs_nonneg _) hD
  simp only [Fin.sum_univ_two]
  calc |(x 0 - z 0) * A i 0 + (x 1 - z 1) * A i 1|
      ≤ |(x 0 - z 0) * A i 0| + |(x 1 - z 1) * A i 1| := abs_add_le _ _
    _ ≤ D * ‖A‖ + D * ‖A‖ := add_le_add (hk 0) (hk 1)
    _ = 2 * D * ‖A‖ := by ring

private lemma lin_sum_diff_abs_le {x x' z : R2} (A : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    |(∑ k : Fin 2, (x k - z k) * A i k) - ∑ k : Fin 2, (x' k - z k) * A i k| ≤
      2 * ‖A‖ * ‖x - x'‖ := by
  have hk : ∀ k : Fin 2, |(x k - x' k) * A i k| ≤ ‖A‖ * ‖x - x'‖ := fun k ↦ by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (abs_entry_le_frobenius A i k) (abs_coord_le_norm (x - x') k)
      (abs_nonneg _) (norm_nonneg _)
  simp only [Fin.sum_univ_two]
  have heq : (x 0 - z 0) * A i 0 + (x 1 - z 1) * A i 1 -
      ((x' 0 - z 0) * A i 0 + (x' 1 - z 1) * A i 1) =
      (x 0 - x' 0) * A i 0 + (x 1 - x' 1) * A i 1 := by ring
  rw [heq]
  calc |(x 0 - x' 0) * A i 0 + (x 1 - x' 1) * A i 1|
      ≤ |(x 0 - x' 0) * A i 0| + |(x 1 - x' 1) * A i 1| := abs_add_le _ _
    _ ≤ ‖A‖ * ‖x - x'‖ + ‖A‖ * ‖x - x'‖ := add_le_add (hk 0) (hk 1)
    _ = 2 * ‖A‖ * ‖x - x'‖ := by ring

private lemma quad_sum_abs_le {x z : R2} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ j : Fin 2, |x j - z j| ≤ D) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    |∑ j : Fin 2, ∑ k : Fin 2, (x j - z j) * (x k - z k) * A j k| ≤ 4 * D ^ 2 * ‖A‖ := by
  have hjk : ∀ j k : Fin 2, |(x j - z j) * (x k - z k) * A j k| ≤ D ^ 2 * ‖A‖ := fun j k ↦ by
    rw [abs_mul, abs_mul]
    have h1 : |x j - z j| * |x k - z k| ≤ D ^ 2 := by
      rw [sq]; exact mul_le_mul (h j) (h k) (abs_nonneg _) hD
    exact mul_le_mul h1 (abs_entry_le_frobenius A j k) (abs_nonneg _) (sq_nonneg D)
  simp only [Fin.sum_univ_two]
  calc |((x 0 - z 0) * (x 0 - z 0) * A 0 0 + (x 0 - z 0) * (x 1 - z 1) * A 0 1) +
        ((x 1 - z 1) * (x 0 - z 0) * A 1 0 + (x 1 - z 1) * (x 1 - z 1) * A 1 1)|
      ≤ |(x 0 - z 0) * (x 0 - z 0) * A 0 0| + |(x 0 - z 0) * (x 1 - z 1) * A 0 1| +
        (|(x 1 - z 1) * (x 0 - z 0) * A 1 0| + |(x 1 - z 1) * (x 1 - z 1) * A 1 1|) := by
          linarith [abs_add_le
            ((x 0 - z 0) * (x 0 - z 0) * A 0 0 + (x 0 - z 0) * (x 1 - z 1) * A 0 1)
            ((x 1 - z 1) * (x 0 - z 0) * A 1 0 + (x 1 - z 1) * (x 1 - z 1) * A 1 1),
            abs_add_le ((x 0 - z 0) * (x 0 - z 0) * A 0 0) ((x 0 - z 0) * (x 1 - z 1) * A 0 1),
            abs_add_le ((x 1 - z 1) * (x 0 - z 0) * A 1 0) ((x 1 - z 1) * (x 1 - z 1) * A 1 1)]
    _ ≤ D ^ 2 * ‖A‖ + D ^ 2 * ‖A‖ + (D ^ 2 * ‖A‖ + D ^ 2 * ‖A‖) :=
        add_le_add (add_le_add (hjk 0 0) (hjk 0 1)) (add_le_add (hjk 1 0) (hjk 1 1))
    _ = 4 * D ^ 2 * ‖A‖ := by ring

private lemma quad_sum_diff_abs_le {x x' z : R2} {D : ℝ} (hD : 0 ≤ D)
    (hx : ∀ j : Fin 2, |x j - z j| ≤ D) (hx' : ∀ j : Fin 2, |x' j - z j| ≤ D)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    |(∑ j : Fin 2, ∑ k : Fin 2, (x j - z j) * (x k - z k) * A j k) -
      ∑ j : Fin 2, ∑ k : Fin 2, (x' j - z j) * (x' k - z k) * A j k| ≤
      8 * D * ‖A‖ * ‖x - x'‖ := by
  have hterm : ∀ j k : Fin 2,
      |((x j - z j) * (x k - z k) - (x' j - z j) * (x' k - z k)) * A j k| ≤
        2 * D * ‖A‖ * ‖x - x'‖ := fun j k ↦ by
    have hfac : (x j - z j) * (x k - z k) - (x' j - z j) * (x' k - z k) =
        (x j - x' j) * (x k - z k) + (x' j - z j) * (x k - x' k) := by ring
    rw [abs_mul, hfac]
    have hdiff : |(x j - x' j) * (x k - z k) + (x' j - z j) * (x k - x' k)| ≤
        2 * D * ‖x - x'‖ := by
      have h1 : |(x j - x' j) * (x k - z k)| ≤ D * ‖x - x'‖ := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul (hx k) (abs_coord_le_norm (x - x') j) (abs_nonneg _) hD
      have h2 : |(x' j - z j) * (x k - x' k)| ≤ D * ‖x - x'‖ := by
        rw [abs_mul]
        exact mul_le_mul (hx' j) (abs_coord_le_norm (x - x') k) (abs_nonneg _) hD
      linarith [abs_add_le ((x j - x' j) * (x k - z k)) ((x' j - z j) * (x k - x' k))]
    calc |(x j - x' j) * (x k - z k) + (x' j - z j) * (x k - x' k)| * |A j k|
        ≤ (2 * D * ‖x - x'‖) * ‖A‖ :=
          mul_le_mul hdiff (abs_entry_le_frobenius A j k) (abs_nonneg _) (by positivity)
      _ = 2 * D * ‖A‖ * ‖x - x'‖ := by ring
  simp only [Fin.sum_univ_two]
  have heq :
      (((x 0 - z 0) * (x 0 - z 0) * A 0 0 + (x 0 - z 0) * (x 1 - z 1) * A 0 1) +
        ((x 1 - z 1) * (x 0 - z 0) * A 1 0 + (x 1 - z 1) * (x 1 - z 1) * A 1 1)) -
      (((x' 0 - z 0) * (x' 0 - z 0) * A 0 0 + (x' 0 - z 0) * (x' 1 - z 1) * A 0 1) +
        ((x' 1 - z 1) * (x' 0 - z 0) * A 1 0 + (x' 1 - z 1) * (x' 1 - z 1) * A 1 1)) =
      (((x 0 - z 0) * (x 0 - z 0) - (x' 0 - z 0) * (x' 0 - z 0)) * A 0 0 +
        ((x 0 - z 0) * (x 1 - z 1) - (x' 0 - z 0) * (x' 1 - z 1)) * A 0 1) +
      (((x 1 - z 1) * (x 0 - z 0) - (x' 1 - z 1) * (x' 0 - z 0)) * A 1 0 +
        ((x 1 - z 1) * (x 1 - z 1) - (x' 1 - z 1) * (x' 1 - z 1)) * A 1 1) := by ring
  rw [heq]
  linarith [hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1,
    abs_add_le
      (((x 0 - z 0) * (x 0 - z 0) - (x' 0 - z 0) * (x' 0 - z 0)) * A 0 0 +
        ((x 0 - z 0) * (x 1 - z 1) - (x' 0 - z 0) * (x' 1 - z 1)) * A 0 1)
      (((x 1 - z 1) * (x 0 - z 0) - (x' 1 - z 1) * (x' 0 - z 0)) * A 1 0 +
        ((x 1 - z 1) * (x 1 - z 1) - (x' 1 - z 1) * (x' 1 - z 1)) * A 1 1),
    abs_add_le
      (((x 0 - z 0) * (x 0 - z 0) - (x' 0 - z 0) * (x' 0 - z 0)) * A 0 0)
      (((x 0 - z 0) * (x 1 - z 1) - (x' 0 - z 0) * (x' 1 - z 1)) * A 0 1),
    abs_add_le
      (((x 1 - z 1) * (x 0 - z 0) - (x' 1 - z 1) * (x' 0 - z 0)) * A 1 0)
      (((x 1 - z 1) * (x 1 - z 1) - (x' 1 - z 1) * (x' 1 - z 1)) * A 1 1)]

private lemma exists_eta_bounds {η : R2 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ∃ M0 M1 M2 : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧ 0 ≤ M2 ∧
      (∀ y : R2, |η y| ≤ M0) ∧
      (∀ j : Fin 2, ∀ y : R2, |pd j η y| ≤ M1) ∧
      (∀ j : Fin 2, ∀ y₁ y₂ : R2, |pd j η y₁ - pd j η y₂| ≤ M2 * ‖y₁ - y₂‖) := by
  have hpd_cd : ∀ j : Fin 2, ContDiff ℝ ∞ (pd j η) := fun j ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff (n := ∞) |>.comp
      (hη.fderiv_right (by simp))
  have hpd_cpt : ∀ j : Fin 2, HasCompactSupport (pd j η) := fun j ↦
    HasCompactSupport.of_support_subset_isCompact hηc fun y hy ↦ by
      by_contra hnot
      have hf0 : fderiv ℝ η y = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_fderiv_subset ℝ h)
      exact hy (by simp [pd, hf0])
  obtain ⟨M0, hM0⟩ := hηc.exists_bound_of_continuous hη.continuous
  obtain ⟨M1, hM1⟩ := (hηc.fderiv ℝ).exists_bound_of_continuous (hη.continuous_fderiv (by simp))
  obtain ⟨L0, hL0⟩ := ((hpd_cpt 0).fderiv ℝ).exists_bound_of_continuous
    ((hpd_cd 0).continuous_fderiv (by simp))
  obtain ⟨L1, hL1⟩ := ((hpd_cpt 1).fderiv ℝ).exists_bound_of_continuous
    ((hpd_cd 1).continuous_fderiv (by simp))
  refine ⟨max M0 0, max M1 0, max (max L0 L1) 0, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, ?_, ?_, ?_⟩
  · intro y
    exact (by simpa [Real.norm_eq_abs] using hM0 y : |η y| ≤ M0).trans (le_max_left _ _)
  · intro j y
    have he1 : ‖(EuclideanSpace.single j (1 : ℝ) : R2)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      fin_cases j <;> simp
    have h1 : |pd j η y| ≤ ‖fderiv ℝ η y‖ := by
      calc |pd j η y| = ‖fderiv ℝ η y (EuclideanSpace.single j 1)‖ := by
            simp [pd, Real.norm_eq_abs]
        _ ≤ ‖fderiv ℝ η y‖ * ‖(EuclideanSpace.single j (1 : ℝ) : R2)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ η y‖ := by rw [he1, mul_one]
    exact h1.trans ((hM1 y).trans (le_max_left _ _))
  · intro j y₁ y₂
    have hbd : ∀ z : R2, ‖fderiv ℝ (pd j η) z‖ ≤ max (max L0 L1) 0 := fun z ↦ by
      fin_cases j
      · exact (hL0 z).trans ((le_max_left L0 L1).trans (le_max_left _ _))
      · exact (hL1 z).trans ((le_max_right L0 L1).trans (le_max_left _ _))
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hpd_cd j).differentiable (by simp) z)
      (fun z _ ↦ hbd z) convex_univ (Set.mem_univ y₂) (Set.mem_univ y₁)
    simpa [Real.norm_eq_abs] using hmv

private lemma abs_integral_le_integral_abs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f

private lemma contDiff_symmVelGrad_entry {w : R2 → R2} (hw : ContDiff ℝ ∞ w) (a b : Fin 2) :
    ContDiff ℝ ∞ (fun z ↦ symmVelGrad w z a b) := by
  have hcomp_cd : ∀ p : Fin 2, ContDiff ℝ ∞ (fun u : R2 ↦ w u p) := fun p ↦
    (EuclideanSpace.proj (𝕜 := ℝ) p).contDiff (n := ∞) |>.comp hw
  have hpd_cd : ∀ p q : Fin 2, ContDiff ℝ ∞ (pd q (fun u : R2 ↦ w u p)) := fun p q ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).contDiff (n := ∞) |>.comp
      ((hcomp_cd p).fderiv_right (by simp))
  have heq : (fun z ↦ symmVelGrad w z a b) =
      fun z ↦ (1 / 2 : ℝ) * (pd b (fun u ↦ w u a) z + pd a (fun u ↦ w u b) z) :=
    funext (symmVelGrad_eq_pd hw a b)
  rw [heq]
  exact contDiff_const.mul ((hpd_cd a b).add (hpd_cd b a))

private lemma continuous_symmVelGrad_norm {w : R2 → R2} (hw : ContDiff ℝ ∞ w) :
    Continuous (fun z : R2 ↦ ‖symmVelGrad w z‖) := by
  have hsq : (fun z : R2 ↦ ‖symmVelGrad w z‖) =
      fun z ↦ Real.sqrt (∑ p : Fin 2, ∑ q : Fin 2, symmVelGrad w z p q ^ 2) := by
    ext z
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp [Real.norm_eq_abs]
  rw [hsq]
  simp only [Fin.sum_univ_two]
  have hc := fun p q ↦ (contDiff_symmVelGrad_entry hw p q).continuous.pow 2
  exact (((hc 0 0).add (hc 0 1)).add ((hc 1 0).add (hc 1 1))).sqrt

private lemma continuous_quad_form {w : R2 → R2} (hw : ContDiff ℝ ∞ w) (x : R2) :
    Continuous (fun z : R2 ↦
      ∑ j : Fin 2, ∑ k : Fin 2, (x j - z j) * (x k - z k) * symmVelGrad w z j k) := by
  have hc : ∀ j k : Fin 2, Continuous (fun z : R2 ↦
      (x j - z j) * (x k - z k) * symmVelGrad w z j k) := fun j k ↦
    ((continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).mul
      (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)).mul
      (contDiff_symmVelGrad_entry hw j k).continuous
  simp only [Fin.sum_univ_two]
  exact ((hc 0 0).add (hc 0 1)).add ((hc 1 0).add (hc 1 1))

private lemma continuousOn_double_setIntegral
    {s₁ : Set ℝ} {s₂ : Set R2} {s₃ : Set R2}
    (hs₁ : IsCompact s₁) (hs₂ : IsCompact s₂) (hs₃ : IsCompact s₃)
    (hs₁m : MeasurableSet s₁) (hs₂m : MeasurableSet s₂)
    (hμ : volume s₁ < (⊤ : ℝ≥0∞)) (hν : volume s₂ < (⊤ : ℝ≥0∞))
    {F : ℝ → R2 → R2 → ℝ} (hF : Continuous fun p : (ℝ × R2) × R2 ↦ F p.1.1 p.1.2 p.2) :
    ContinuousOn (fun x : R2 ↦ ∫ t in s₁, ∫ y in s₂, F t y x) s₃ := by
  obtain ⟨B, hB⟩ := ((hs₁.prod hs₂).prod hs₃).exists_bound_of_continuousOn hF.continuousOn
  have hinner : ∀ x ∈ s₃, ContinuousOn (fun t : ℝ ↦ ∫ y in s₂, F t y x) s₁ := fun x hx ↦
    continuousOn_of_dominated (bound := fun _ ↦ max B 0)
      (fun t _ ↦ (hF.comp ((continuous_const.prodMk continuous_id).prodMk
        continuous_const)).aestronglyMeasurable)
      (fun t ht ↦ ae_restrict_of_forall_mem hs₂m fun y hy ↦
        (hB ((t, y), x) ⟨⟨ht, hy⟩, hx⟩).trans (le_max_left B 0))
      (integrableOn_const hν.ne)
      (ae_restrict_of_forall_mem hs₂m fun y _ ↦
        (hF.comp ((continuous_id.prodMk continuous_const).prodMk
          continuous_const)).continuousOn)
  refine continuousOn_of_dominated (bound := fun _ ↦ volume.real s₂ * max B 0)
    (fun x hx ↦ (hinner x hx).aestronglyMeasurable hs₁m)
    (fun x hx ↦ ae_restrict_of_forall_mem hs₁m fun t ht ↦ by
      rw [Real.norm_eq_abs]
      have hiy : IntegrableOn (fun y ↦ F t y x) s₂ volume :=
        (hF.comp ((continuous_const.prodMk continuous_id).prodMk
          continuous_const)).continuousOn.integrableOn_compact hs₂
      calc |∫ y in s₂, F t y x| ≤ ∫ y in s₂, |F t y x| := abs_integral_le_integral_abs _
        _ ≤ ∫ _ in s₂, max B 0 := setIntegral_mono_on hiy.abs (integrableOn_const hν.ne) hs₂m
            fun y hy ↦ by
              simpa [Real.norm_eq_abs] using (hB ((t, y), x) ⟨⟨ht, hy⟩, hx⟩).trans (le_max_left B 0)
        _ = volume.real s₂ * max B 0 := by rw [setIntegral_const, smul_eq_mul])
    (integrableOn_const hμ.ne)
    (ae_restrict_of_forall_mem hs₁m fun t ht ↦
      continuousOn_of_dominated (bound := fun _ ↦ max B 0)
        (fun x _ ↦ (hF.comp ((continuous_const.prodMk continuous_id).prodMk
          continuous_const)).aestronglyMeasurable)
        (fun x hx ↦ ae_restrict_of_forall_mem hs₂m fun y hy ↦
          (hB ((t, y), x) ⟨⟨ht, hy⟩, hx⟩).trans (le_max_left B 0))
        (integrableOn_const hν.ne)
        (ae_restrict_of_forall_mem hs₂m fun y _ ↦
          (hF.comp ((continuous_const.prodMk continuous_const).prodMk
            continuous_id)).continuousOn))

private lemma integrableOn_of_abs_le {U : Set R2} {f g : R2 → ℝ}
    (hf : Continuous f) (hg : IntegrableOn g U volume) (hU : MeasurableSet U)
    (hbd : ∀ z ∈ U, |f z| ≤ g z) : IntegrableOn f U volume :=
  hg.mono' hf.aestronglyMeasurable
    (ae_restrict_of_forall_mem hU fun z hz ↦ by simpa [Real.norm_eq_abs] using hbd z hz)

/-- Uniform bound and Lipschitz estimate for `temamMain U η ε w` on `closure U` in terms of
`∫ z in U, ‖w z‖ + ∫ z in U, ‖symmVelGrad w z‖`. -/
theorem temamMain_bound_and_lipschitz {U : Set R2} {x₀ : R2} {ρ ε : ℝ}
    (hU : IsStarShapedWrtBall U x₀ ρ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {η : R2 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
      ∀ (w : R2 → R2), ContDiff ℝ ∞ w →
        let N := (∫ z in U, ‖w z‖) + ∫ z in U, ‖symmVelGrad w z‖
        (∀ x ∈ closure U, ‖temamMain U η ε w x‖ ≤ B * N) ∧
        (∀ x ∈ closure U, ∀ x' ∈ closure U,
          ‖temamMain U η ε w x - temamMain U η ε w x'‖ ≤ L * N * ‖x - x'‖) := by
  obtain ⟨R, hR_sub⟩ := hU.isBounded.closure.subset_closedBall x₀
  let D : ℝ := 2 * max R 0 + 1
  have hD_pos : 0 < D := by positivity
  have hcoord_le : ∀ x ∈ closure U, ∀ z ∈ closure U, ∀ j : Fin 2, |x j - z j| ≤ D := by
    intro x hx z hz j
    have h1 : ‖x - x₀‖ ≤ max R 0 :=
      (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hR_sub hx) : ‖x - x₀‖ ≤ R).trans
        (le_max_left R 0)
    have h2 : ‖z - x₀‖ ≤ max R 0 :=
      (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hR_sub hz) : ‖z - x₀‖ ≤ R).trans
        (le_max_left R 0)
    calc |x j - z j| ≤ ‖x - z‖ := abs_coord_le_norm (x - z) j
      _ = ‖(x - x₀) - (z - x₀)‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖z - x₀‖ := norm_sub_le _ _
      _ ≤ D := by dsimp only [D]; linarith
  obtain ⟨M0, M1, M2, hM0, hM1, hM2, hη_bd, hpd_bd, hpd_lip⟩ := exists_eta_bounds hη hηc
  have hpd_cd : ∀ j : Fin 2, ContDiff ℝ ∞ (pd j η) := fun j ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff (n := ∞) |>.comp
      (hη.fderiv_right (by simp))
  let B0 : ℝ := 2 * (3 * M0 + 2 * D * M1 + 4 * M0 * D + 4 * ε⁻¹ ^ 4 * M1 * D ^ 2)
  let L0 : ℝ := 2 * (2 * M1 + 4 * M0 + 4 * ε⁻¹ ^ 4 * (M2 * ε⁻¹ * D ^ 2 + 2 * M1 * D))
  have hB0_nn : 0 ≤ B0 := by positivity
  have hL0_nn : 0 ≤ L0 := by positivity
  refine ⟨B0, L0, hB0_nn, hL0_nn, fun w hw ↦ ?_⟩
  have hU_meas : MeasurableSet U := hU.isOpen.measurableSet
  have hE_cont : Continuous (fun z : R2 ↦ ‖symmVelGrad w z‖) := continuous_symmVelGrad_norm hw
  have hE_int : IntegrableOn (fun z ↦ ‖symmVelGrad w z‖) U volume :=
    (hE_cont.continuousOn.integrableOn_compact hU.isBounded.isCompact_closure).mono_set
      subset_closure
  have hw_int : IntegrableOn (fun z ↦ ‖w z‖) U volume :=
    (hw.continuous.norm.continuousOn.integrableOn_compact hU.isBounded.isCompact_closure).mono_set
      subset_closure
  have hIw_nn : 0 ≤ ∫ z in U, ‖w z‖ := setIntegral_nonneg hU_meas fun _ _ ↦ norm_nonneg _
  have hIE_nn : 0 ≤ ∫ z in U, ‖symmVelGrad w z‖ :=
    setIntegral_nonneg hU_meas fun _ _ ↦ norm_nonneg _
  have hwi_le : ∀ z : R2, ∀ i : Fin 2, |w z i| ≤ ‖w z‖ := fun z i ↦ abs_coord_le_norm (w z) i
  have hinv_le : ∀ t ∈ Icc (0 : ℝ) (1 - ε), (1 - t)⁻¹ ≤ ε⁻¹ := fun t ht ↦
    inv_anti₀ hε0 (by linarith [ht.2])
  have hinv_nn : ∀ t ∈ Icc (0 : ℝ) (1 - ε), 0 ≤ (1 - t)⁻¹ := fun t ht ↦
    inv_nonneg.mpr (by linarith [ht.2])
  let F1 : R2 → Fin 2 → R2 → ℝ := fun x i y ↦
    w y i * (3 * η y - ∑ j : Fin 2, (x j - y j) * fderiv ℝ η y (EuclideanSpace.single j 1))
  let F2 : R2 → Fin 2 → R2 → ℝ := fun x i y ↦
    η y * ∑ k : Fin 2, (x k - y k) * symmVelGrad w y i k
  let F3 : R2 → Fin 2 → ℝ → R2 → ℝ := fun x i t z ↦
    ((1 - t)⁻¹) ^ 4 * fderiv ℝ η (((1 - t)⁻¹ : ℝ) • (z - t • x)) (EuclideanSpace.single i 1) *
      ∑ j : Fin 2, ∑ k : Fin 2, (x j - z j) * (x k - z k) * symmVelGrad w z j k
  have hF1_c : ∀ x i, Continuous (F1 x i) := fun x i ↦ by
    have hcomp : Continuous (fun y : R2 ↦ w y i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hw.continuous
    have hp : ∀ j : Fin 2, Continuous (fun y : R2 ↦ (x j - y j) * pd j η y) := fun j ↦
      (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).mul (hpd_cd j).continuous
    refine hcomp.mul ((continuous_const.mul hη.continuous).sub ?_)
    simp only [Fin.sum_univ_two]; exact (hp 0).add (hp 1)
  have hF2_c : ∀ x i, Continuous (F2 x i) := fun x i ↦ by
    have hp : ∀ k : Fin 2, Continuous (fun y : R2 ↦ (x k - y k) * symmVelGrad w y i k) := fun k ↦
      (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).mul
        (contDiff_symmVelGrad_entry hw i k).continuous
    refine hη.continuous.mul ?_
    simp only [Fin.sum_univ_two]; exact (hp 0).add (hp 1)
  have hF3_c : ∀ x i t, Continuous (F3 x i t) := fun x i t ↦
    (continuous_const.mul ((hpd_cd i).continuous.comp
      ((continuous_id.sub continuous_const).const_smul ((1 - t)⁻¹ : ℝ)))).mul
      (continuous_quad_form hw x)
  have hF1_int : ∀ x ∈ closure U, ∀ i, IntegrableOn (F1 x i) U volume := fun x hx i ↦
    integrableOn_of_abs_le (hF1_c x i) (hw_int.const_mul (3 * M0 + 2 * D * M1)) hU_meas
      fun y hy ↦ by
      have hterm : |3 * η y - ∑ j : Fin 2, (x j - y j) * pd j η y| ≤ 3 * M0 + 2 * D * M1 := by
        simp only [Fin.sum_univ_two]
        have h0 : |(x 0 - y 0) * pd 0 η y| ≤ D * M1 := by
          rw [abs_mul]
          exact mul_le_mul (hcoord_le x hx y (subset_closure hy) 0) (hpd_bd 0 y)
            (abs_nonneg _) hD_pos.le
        have h1 : |(x 1 - y 1) * pd 1 η y| ≤ D * M1 := by
          rw [abs_mul]
          exact mul_le_mul (hcoord_le x hx y (subset_closure hy) 1) (hpd_bd 1 y)
            (abs_nonneg _) hD_pos.le
        have h3 : |3 * η y| ≤ 3 * M0 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          linarith [hη_bd y]
        linarith [abs_sub (3 * η y) ((x 0 - y 0) * pd 0 η y + (x 1 - y 1) * pd 1 η y),
          abs_add_le ((x 0 - y 0) * pd 0 η y) ((x 1 - y 1) * pd 1 η y)]
      dsimp only [F1]; rw [abs_mul]
      calc |w y i| * |3 * η y - ∑ j : Fin 2, (x j - y j) * pd j η y|
          ≤ ‖w y‖ * (3 * M0 + 2 * D * M1) :=
            mul_le_mul (hwi_le y i) hterm (abs_nonneg _) (norm_nonneg _)
        _ = (3 * M0 + 2 * D * M1) * ‖w y‖ := mul_comm _ _
  have hF2_int : ∀ x ∈ closure U, ∀ i, IntegrableOn (F2 x i) U volume := fun x hx i ↦
    integrableOn_of_abs_le (hF2_c x i) (hE_int.const_mul (2 * M0 * D)) hU_meas fun y hy ↦ by
      dsimp only [F2]; rw [abs_mul]
      calc |η y| * |∑ k : Fin 2, (x k - y k) * symmVelGrad w y i k|
          ≤ M0 * (2 * D * ‖symmVelGrad w y‖) :=
            mul_le_mul (hη_bd y) (lin_sum_abs_le hD_pos.le
              (hcoord_le x hx y (subset_closure hy)) _ i) (abs_nonneg _) hM0
        _ = (2 * M0 * D) * ‖symmVelGrad w y‖ := by ring
  have hF3_bd : ∀ x ∈ closure U, ∀ i, ∀ t ∈ Icc (0 : ℝ) (1 - ε), ∀ z ∈ U,
      |F3 x i t z| ≤ (4 * ε⁻¹ ^ 4 * M1 * D ^ 2) * ‖symmVelGrad w z‖ := by
    intro x hx i t ht z hz
    dsimp only [F3]; rw [abs_mul, abs_mul]
    have hpow : |(1 - t)⁻¹ ^ 4| ≤ ε⁻¹ ^ 4 := by
      rw [abs_of_nonneg (pow_nonneg (hinv_nn t ht) 4)]
      exact pow_le_pow_left₀ (hinv_nn t ht) (hinv_le t ht) 4
    have hpd : |pd i η (((1 - t)⁻¹ : ℝ) • (z - t • x))| ≤ M1 := hpd_bd i _
    have hq := quad_sum_abs_le hD_pos.le (hcoord_le x hx z (subset_closure hz)) (symmVelGrad w z)
    calc |(1 - t)⁻¹ ^ 4| * |pd i η (((1 - t)⁻¹ : ℝ) • (z - t • x))| *
            |∑ j : Fin 2, ∑ k : Fin 2, (x j - z j) * (x k - z k) * symmVelGrad w z j k|
        ≤ (ε⁻¹ ^ 4 * M1) * (4 * D ^ 2 * ‖symmVelGrad w z‖) :=
          mul_le_mul (mul_le_mul hpow hpd (abs_nonneg _) (by positivity)) hq
            (abs_nonneg _) (by positivity)
      _ = (4 * ε⁻¹ ^ 4 * M1 * D ^ 2) * ‖symmVelGrad w z‖ := by ring
  have hF3_int : ∀ x ∈ closure U, ∀ i, ∀ t ∈ Icc (0 : ℝ) (1 - ε),
      IntegrableOn (F3 x i t) U volume := fun x hx i t ht ↦
    integrableOn_of_abs_le (hF3_c x i t) (hE_int.const_mul (4 * ε⁻¹ ^ 4 * M1 * D ^ 2)) hU_meas
      (hF3_bd x hx i t ht)
  have hF3_t_cont : ∀ x ∈ closure U, ∀ i,
      ContinuousOn (fun t : ℝ ↦ ∫ z in U, F3 x i t z) (Icc 0 (1 - ε)) := by
    intro x hx i t₀ ht₀
    have hsub_ne : ∀ t ∈ Icc (0 : ℝ) (1 - ε), (1 - t) ≠ 0 := fun t ht ↦ by linarith [ht.2]
    refine continuousWithinAt_of_dominated
      (bound := fun z ↦ (4 * ε⁻¹ ^ 4 * M1 * D ^ 2) * ‖symmVelGrad w z‖)
      (Eventually.of_forall fun t ↦ (hF3_c x i t).aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun t ht ↦
        ae_restrict_of_forall_mem hU_meas fun z hz ↦ by
          simpa [Real.norm_eq_abs] using hF3_bd x hx i t ht z hz)
      (hE_int.const_mul _)
      (ae_restrict_of_forall_mem hU_meas fun z _ ↦ by
        have hcont_t : ContinuousAt (fun t : ℝ ↦ F3 x i t z) t₀ := by
          have h1 : ContinuousAt (fun t : ℝ ↦ (1 - t)⁻¹) t₀ :=
            (continuous_const.sub continuous_id).continuousAt.inv₀ (hsub_ne t₀ ht₀)
          have h2 : ContinuousAt (fun t : ℝ ↦ ((1 - t)⁻¹ : ℝ) • (z - t • x)) t₀ :=
            h1.smul (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt
          exact ((h1.pow 4).mul ((hpd_cd i).continuous.continuousAt.comp h2)).mul continuousAt_const
        exact hcont_t.continuousWithinAt)
  have hF3_t_int : ∀ x ∈ closure U, ∀ i,
      IntervalIntegrable (fun t : ℝ ↦ ∫ z in U, F3 x i t z) volume 0 (1 - ε) := fun x hx i ↦
    (hF3_t_cont x hx i).intervalIntegrable_of_Icc (by linarith)
  have hI12_bd : ∀ x ∈ closure U, ∀ i,
      |∫ y in U, F1 x i y| ≤ (3 * M0 + 2 * D * M1) * ∫ z in U, ‖w z‖ ∧
      |∫ y in U, F2 x i y| ≤ (2 * M0 * D) * ∫ z in U, ‖symmVelGrad w z‖ := by
    intro x hx i
    constructor
    · calc |∫ y in U, F1 x i y| ≤ ∫ y in U, |F1 x i y| := abs_integral_le_integral_abs _
        _ ≤ ∫ y in U, (3 * M0 + 2 * D * M1) * ‖w y‖ :=
            setIntegral_mono_on (hF1_int x hx i).abs (hw_int.const_mul _) hU_meas fun y hy ↦ by
              have hterm : |3 * η y - ∑ j : Fin 2, (x j - y j) * pd j η y| ≤
                  3 * M0 + 2 * D * M1 := by
                simp only [Fin.sum_univ_two]
                have h0 : |(x 0 - y 0) * pd 0 η y| ≤ D * M1 := by
                  rw [abs_mul]
                  exact mul_le_mul (hcoord_le x hx y (subset_closure hy) 0) (hpd_bd 0 y)
                    (abs_nonneg _) hD_pos.le
                have h1 : |(x 1 - y 1) * pd 1 η y| ≤ D * M1 := by
                  rw [abs_mul]
                  exact mul_le_mul (hcoord_le x hx y (subset_closure hy) 1) (hpd_bd 1 y)
                    (abs_nonneg _) hD_pos.le
                have h3 : |3 * η y| ≤ 3 * M0 := by
                  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith [hη_bd y]
                linarith [abs_sub (3 * η y) ((x 0 - y 0) * pd 0 η y + (x 1 - y 1) * pd 1 η y),
                  abs_add_le ((x 0 - y 0) * pd 0 η y) ((x 1 - y 1) * pd 1 η y)]
              dsimp only [F1]; rw [abs_mul]
              calc |w y i| * |3 * η y - ∑ j : Fin 2, (x j - y j) * pd j η y|
                  ≤ ‖w y‖ * (3 * M0 + 2 * D * M1) :=
                    mul_le_mul (hwi_le y i) hterm (abs_nonneg _) (norm_nonneg _)
                _ = (3 * M0 + 2 * D * M1) * ‖w y‖ := mul_comm _ _
        _ = (3 * M0 + 2 * D * M1) * ∫ z in U, ‖w z‖ := integral_const_mul _ _
    · calc |∫ y in U, F2 x i y| ≤ ∫ y in U, |F2 x i y| := abs_integral_le_integral_abs _
        _ ≤ ∫ y in U, (2 * M0 * D) * ‖symmVelGrad w y‖ :=
            setIntegral_mono_on (hF2_int x hx i).abs (hE_int.const_mul _) hU_meas fun y hy ↦ by
              dsimp only [F2]; rw [abs_mul]
              calc |η y| * |∑ k : Fin 2, (x k - y k) * symmVelGrad w y i k|
                  ≤ M0 * (2 * D * ‖symmVelGrad w y‖) :=
                    mul_le_mul (hη_bd y) (lin_sum_abs_le hD_pos.le
                      (hcoord_le x hx y (subset_closure hy)) _ i) (abs_nonneg _) hM0
                _ = (2 * M0 * D) * ‖symmVelGrad w y‖ := by ring
        _ = (2 * M0 * D) * ∫ z in U, ‖symmVelGrad w z‖ := integral_const_mul _ _
  have hcomp_bd : ∀ x ∈ closure U, ∀ i : Fin 2,
      |temamMain U η ε w x i| ≤ (B0 / 2) * ((∫ z in U, ‖w z‖) + ∫ z in U, ‖symmVelGrad w z‖) := by
    intro x hx i
    have h1 := (hI12_bd x hx i).1
    have h2 := (hI12_bd x hx i).2
    have h3 : |∫ t in (0 : ℝ)..(1 - ε), ∫ z in U, F3 x i t z| ≤
        (4 * ε⁻¹ ^ 4 * M1 * D ^ 2) * ∫ z in U, ‖symmVelGrad w z‖ := by
      have hle_t : ∀ t ∈ Icc (0 : ℝ) (1 - ε),
          ‖∫ z in U, F3 x i t z‖ ≤ (4 * ε⁻¹ ^ 4 * M1 * D ^ 2) * ∫ z in U, ‖symmVelGrad w z‖ :=
        fun t ht ↦ by
          rw [Real.norm_eq_abs]
          calc |∫ z in U, F3 x i t z| ≤ ∫ z in U, |F3 x i t z| := abs_integral_le_integral_abs _
            _ ≤ ∫ z in U, (4 * ε⁻¹ ^ 4 * M1 * D ^ 2) * ‖symmVelGrad w z‖ :=
                setIntegral_mono_on (hF3_int x hx i t ht).abs (hE_int.const_mul _) hU_meas
                  (hF3_bd x hx i t ht)
            _ = (4 * ε⁻¹ ^ 4 * M1 * D ^ 2) * ∫ z in U, ‖symmVelGrad w z‖ := integral_const_mul _ _
      calc |∫ t in (0 : ℝ)..(1 - ε), ∫ z in U, F3 x i t z|
          ≤ ((4 * ε⁻¹ ^ 4 * M1 * D ^ 2) * ∫ z in U, ‖symmVelGrad w z‖) * |(1 - ε) - 0| := by
            simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
              fun t ht ↦ hle_t t (by rwa [uIoc_of_le (by linarith : (0 : ℝ) ≤ 1 - ε)] at ht |>
                Ioc_subset_Icc_self)
        _ ≤ (4 * ε⁻¹ ^ 4 * M1 * D ^ 2) * ∫ z in U, ‖symmVelGrad w z‖ := by
            have hab : |(1 - ε) - 0| ≤ 1 := by
              rw [sub_zero, abs_of_nonneg (by linarith)]; linarith
            nlinarith [mul_nonneg (show 0 ≤ 4 * ε⁻¹ ^ 4 * M1 * D ^ 2 by positivity) hIE_nn]
    have htm : temamMain U η ε w x i =
        (∫ y in U, F1 x i y) - 2 * (∫ y in U, F2 x i y) +
          ∫ t in (0 : ℝ)..(1 - ε), ∫ z in U, F3 x i t z := rfl
    rw [htm]
    have htri := abs_add_le ((∫ y in U, F1 x i y) - 2 * (∫ y in U, F2 x i y))
      (∫ t in (0 : ℝ)..(1 - ε), ∫ z in U, F3 x i t z)
    have htri2 := abs_sub (∫ y in U, F1 x i y) (2 * ∫ y in U, F2 x i y)
    have h2' : |2 * ∫ y in U, F2 x i y| ≤ 4 * M0 * D * ∫ z in U, ‖symmVelGrad w z‖ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hc1 : 0 ≤ 3 * M0 + 2 * D * M1 := by positivity
    have hc2 : 0 ≤ 4 * M0 * D + 4 * ε⁻¹ ^ 4 * M1 * D ^ 2 := by positivity
    dsimp only [B0]; nlinarith
  have hcomp_lip : ∀ x ∈ closure U, ∀ x' ∈ closure U, ∀ i : Fin 2,
      |temamMain U η ε w x i - temamMain U η ε w x' i| ≤
        (L0 / 2) * ((∫ z in U, ‖w z‖) + ∫ z in U, ‖symmVelGrad w z‖) * ‖x - x'‖ := by
    intro x hx x' hx' i
    have h1 : |(∫ y in U, F1 x i y) - ∫ y in U, F1 x' i y| ≤
        2 * M1 * (∫ z in U, ‖w z‖) * ‖x - x'‖ := by
      rw [← integral_sub (hF1_int x hx i) (hF1_int x' hx' i)]
      calc |∫ y in U, (F1 x i y - F1 x' i y)|
          ≤ ∫ y in U, |F1 x i y - F1 x' i y| := abs_integral_le_integral_abs _
        _ ≤ ∫ y in U, (2 * M1 * ‖x - x'‖) * ‖w y‖ :=
            setIntegral_mono_on ((hF1_int x hx i).sub (hF1_int x' hx' i)).abs
              (hw_int.const_mul _) hU_meas fun y _ ↦ by
                have hfac : F1 x i y - F1 x' i y =
                    -(w y i * ((x 0 - x' 0) * pd 0 η y + (x 1 - x' 1) * pd 1 η y)) := by
                  simp only [F1, pd, Fin.sum_univ_two]; ring
                rw [hfac, abs_neg, abs_mul]
                have hsum : |(x 0 - x' 0) * pd 0 η y + (x 1 - x' 1) * pd 1 η y| ≤
                    2 * M1 * ‖x - x'‖ := by
                  have hk : ∀ j : Fin 2, |(x j - x' j) * pd j η y| ≤ M1 * ‖x - x'‖ := fun j ↦ by
                    rw [abs_mul, mul_comm]
                    exact mul_le_mul (hpd_bd j y) (abs_coord_le_norm (x - x') j)
                      (abs_nonneg _) hM1
                  linarith [abs_add_le ((x 0 - x' 0) * pd 0 η y) ((x 1 - x' 1) * pd 1 η y),
                    hk 0, hk 1]
                calc |w y i| * |(x 0 - x' 0) * pd 0 η y + (x 1 - x' 1) * pd 1 η y|
                    ≤ ‖w y‖ * (2 * M1 * ‖x - x'‖) :=
                      mul_le_mul (hwi_le y i) hsum (abs_nonneg _) (norm_nonneg _)
                  _ = (2 * M1 * ‖x - x'‖) * ‖w y‖ := mul_comm _ _
        _ = 2 * M1 * (∫ z in U, ‖w z‖) * ‖x - x'‖ := by rw [integral_const_mul]; ring
    have h2 : |(∫ y in U, F2 x i y) - ∫ y in U, F2 x' i y| ≤
        2 * M0 * (∫ z in U, ‖symmVelGrad w z‖) * ‖x - x'‖ := by
      rw [← integral_sub (hF2_int x hx i) (hF2_int x' hx' i)]
      calc |∫ y in U, (F2 x i y - F2 x' i y)|
          ≤ ∫ y in U, |F2 x i y - F2 x' i y| := abs_integral_le_integral_abs _
        _ ≤ ∫ y in U, (2 * M0 * ‖x - x'‖) * ‖symmVelGrad w y‖ :=
            setIntegral_mono_on ((hF2_int x hx i).sub (hF2_int x' hx' i)).abs
              (hE_int.const_mul _) hU_meas fun y _ ↦ by
                have hfac : F2 x i y - F2 x' i y = η y *
                    ((∑ k : Fin 2, (x k - y k) * symmVelGrad w y i k) -
                      ∑ k : Fin 2, (x' k - y k) * symmVelGrad w y i k) := by
                  dsimp only [F2]; ring
                rw [hfac, abs_mul]
                calc |η y| * |(∑ k : Fin 2, (x k - y k) * symmVelGrad w y i k) -
                        ∑ k : Fin 2, (x' k - y k) * symmVelGrad w y i k|
                    ≤ M0 * (2 * ‖symmVelGrad w y‖ * ‖x - x'‖) :=
                      mul_le_mul (hη_bd y) (lin_sum_diff_abs_le _ i) (abs_nonneg _) hM0
                  _ = (2 * M0 * ‖x - x'‖) * ‖symmVelGrad w y‖ := by ring
        _ = 2 * M0 * (∫ z in U, ‖symmVelGrad w z‖) * ‖x - x'‖ := by rw [integral_const_mul]; ring
    have h3 : |(∫ t in (0 : ℝ)..(1 - ε), ∫ z in U, F3 x i t z) -
        ∫ t in (0 : ℝ)..(1 - ε), ∫ z in U, F3 x' i t z| ≤
        4 * ε⁻¹ ^ 4 * (M2 * ε⁻¹ * D ^ 2 + 2 * M1 * D) *
          (∫ z in U, ‖symmVelGrad w z‖) * ‖x - x'‖ := by
      rw [← intervalIntegral.integral_sub (hF3_t_int x hx i) (hF3_t_int x' hx' i)]
      let C3 : ℝ := 4 * ε⁻¹ ^ 4 * (M2 * ε⁻¹ * D ^ 2 + 2 * M1 * D)
      have hC3_nn : 0 ≤ C3 := by positivity
      have hle_t : ∀ t ∈ Icc (0 : ℝ) (1 - ε),
          ‖(∫ z in U, F3 x i t z) - ∫ z in U, F3 x' i t z‖ ≤
            C3 * (∫ z in U, ‖symmVelGrad w z‖) * ‖x - x'‖ := fun t ht ↦ by
        rw [Real.norm_eq_abs, ← integral_sub (hF3_int x hx i t ht) (hF3_int x' hx' i t ht)]
        calc |∫ z in U, (F3 x i t z - F3 x' i t z)|
            ≤ ∫ z in U, |F3 x i t z - F3 x' i t z| := abs_integral_le_integral_abs _
          _ ≤ ∫ z in U, (C3 * ‖x - x'‖) * ‖symmVelGrad w z‖ :=
              setIntegral_mono_on ((hF3_int x hx i t ht).sub (hF3_int x' hx' i t ht)).abs
                (hE_int.const_mul _) hU_meas fun z hz ↦ by
                  let y := ((1 - t)⁻¹ : ℝ) • (z - t • x)
                  let y' := ((1 - t)⁻¹ : ℝ) • (z - t • x')
                  let Q := ∑ j : Fin 2, ∑ k : Fin 2,
                    (x j - z j) * (x k - z k) * symmVelGrad w z j k
                  let Q' := ∑ j : Fin 2, ∑ k : Fin 2,
                    (x' j - z j) * (x' k - z k) * symmVelGrad w z j k
                  have hfac : F3 x i t z - F3 x' i t z = ((1 - t)⁻¹) ^ 4 *
                      ((pd i η y - pd i η y') * Q + pd i η y' * (Q - Q')) := by
                    simp only [F3, pd, y, y', Q, Q']; ring
                  have hpow : |(1 - t)⁻¹ ^ 4| ≤ ε⁻¹ ^ 4 := by
                    rw [abs_of_nonneg (pow_nonneg (hinv_nn t ht) 4)]
                    exact pow_le_pow_left₀ (hinv_nn t ht) (hinv_le t ht) 4
                  have hdy : ‖y - y'‖ ≤ ε⁻¹ * ‖x - x'‖ := by
                    have hsub : y - y' = (((1 - t)⁻¹ * t) : ℝ) • (x' - x) := by
                      simp only [y, y', ← smul_sub, sub_sub_sub_cancel_left, ← smul_sub, smul_smul]
                    rw [hsub, norm_smul, norm_sub_rev, Real.norm_of_nonneg
                      (mul_nonneg (hinv_nn t ht) ht.1)]
                    have h1 : (1 - t)⁻¹ * t ≤ ε⁻¹ := by
                      calc (1 - t)⁻¹ * t ≤ (1 - t)⁻¹ * 1 :=
                            mul_le_mul_of_nonneg_left (by linarith [ht.2]) (hinv_nn t ht)
                        _ = (1 - t)⁻¹ := mul_one _
                        _ ≤ ε⁻¹ := hinv_le t ht
                    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
                  have hp1 : |(pd i η y - pd i η y') * Q| ≤
                      M2 * ε⁻¹ * (4 * D ^ 2 * ‖symmVelGrad w z‖) * ‖x - x'‖ := by
                    rw [abs_mul]
                    have hl : |pd i η y - pd i η y'| ≤ M2 * ε⁻¹ * ‖x - x'‖ :=
                      (hpd_lip i y y').trans (by
                        calc M2 * ‖y - y'‖ ≤ M2 * (ε⁻¹ * ‖x - x'‖) :=
                              mul_le_mul_of_nonneg_left hdy hM2
                          _ = M2 * ε⁻¹ * ‖x - x'‖ := by ring)
                    have hq := quad_sum_abs_le hD_pos.le
                      (hcoord_le x hx z (subset_closure hz)) (symmVelGrad w z)
                    calc |pd i η y - pd i η y'| * |Q|
                        ≤ (M2 * ε⁻¹ * ‖x - x'‖) * (4 * D ^ 2 * ‖symmVelGrad w z‖) :=
                          mul_le_mul hl hq (abs_nonneg _) (by positivity)
                      _ = M2 * ε⁻¹ * (4 * D ^ 2 * ‖symmVelGrad w z‖) * ‖x - x'‖ := by ring
                  have hp2 : |pd i η y' * (Q - Q')| ≤
                      M1 * (8 * D * ‖symmVelGrad w z‖ * ‖x - x'‖) := by
                    rw [abs_mul]
                    exact mul_le_mul (hpd_bd i y')
                      (quad_sum_diff_abs_le hD_pos.le (hcoord_le x hx z (subset_closure hz))
                        (hcoord_le x' hx' z (subset_closure hz)) (symmVelGrad w z))
                      (abs_nonneg _) hM1
                  rw [hfac, abs_mul]
                  calc |(1 - t)⁻¹ ^ 4| * |(pd i η y - pd i η y') * Q + pd i η y' * (Q - Q')|
                      ≤ ε⁻¹ ^ 4 * (M2 * ε⁻¹ * (4 * D ^ 2 * ‖symmVelGrad w z‖) * ‖x - x'‖ +
                          M1 * (8 * D * ‖symmVelGrad w z‖ * ‖x - x'‖)) :=
                        mul_le_mul hpow ((abs_add_le _ _).trans (add_le_add hp1 hp2))
                          (abs_nonneg _) (by positivity)
                    _ = (C3 * ‖x - x'‖) * ‖symmVelGrad w z‖ := by dsimp only [C3]; ring
          _ = C3 * (∫ z in U, ‖symmVelGrad w z‖) * ‖x - x'‖ := by rw [integral_const_mul]; ring
      calc |∫ t in (0 : ℝ)..(1 - ε), ((∫ z in U, F3 x i t z) - ∫ z in U, F3 x' i t z)|
          ≤ (C3 * (∫ z in U, ‖symmVelGrad w z‖) * ‖x - x'‖) * |(1 - ε) - 0| := by
            simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
              fun t ht ↦ hle_t t (by rwa [uIoc_of_le (by linarith : (0 : ℝ) ≤ 1 - ε)] at ht |>
                Ioc_subset_Icc_self)
        _ ≤ C3 * (∫ z in U, ‖symmVelGrad w z‖) * ‖x - x'‖ := by
            have hab : |(1 - ε) - 0| ≤ 1 := by
              rw [sub_zero, abs_of_nonneg (by linarith)]; linarith
            nlinarith [mul_nonneg (mul_nonneg hC3_nn hIE_nn) (norm_nonneg (x - x'))]
    have hsub_eq : temamMain U η ε w x i - temamMain U η ε w x' i =
        ((∫ y in U, F1 x i y) - ∫ y in U, F1 x' i y) -
          2 * ((∫ y in U, F2 x i y) - ∫ y in U, F2 x' i y) +
          ((∫ t in (0 : ℝ)..(1 - ε), ∫ z in U, F3 x i t z) -
            ∫ t in (0 : ℝ)..(1 - ε), ∫ z in U, F3 x' i t z) := by
      dsimp only [temamMain, F1, F2, F3]; ring
    rw [hsub_eq]
    have htri := abs_add_le
      (((∫ y in U, F1 x i y) - ∫ y in U, F1 x' i y) -
        2 * ((∫ y in U, F2 x i y) - ∫ y in U, F2 x' i y))
      ((∫ t in (0 : ℝ)..(1 - ε), ∫ z in U, F3 x i t z) -
        ∫ t in (0 : ℝ)..(1 - ε), ∫ z in U, F3 x' i t z)
    have htri2 := abs_sub
      ((∫ y in U, F1 x i y) - ∫ y in U, F1 x' i y)
      (2 * ((∫ y in U, F2 x i y) - ∫ y in U, F2 x' i y))
    have h2' : |2 * ((∫ y in U, F2 x i y) - ∫ y in U, F2 x' i y)| ≤
        4 * M0 * (∫ z in U, ‖symmVelGrad w z‖) * ‖x - x'‖ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hc1 : 0 ≤ 2 * M1 := by positivity
    have hc2 : 0 ≤ 4 * M0 + 4 * ε⁻¹ ^ 4 * (M2 * ε⁻¹ * D ^ 2 + 2 * M1 * D) := by positivity
    have hsum_le :
        2 * M1 * (∫ z in U, ‖w z‖) +
          (4 * M0 + 4 * ε⁻¹ ^ 4 * (M2 * ε⁻¹ * D ^ 2 + 2 * M1 * D)) *
            (∫ z in U, ‖symmVelGrad w z‖) ≤
          (L0 / 2) * ((∫ z in U, ‖w z‖) + ∫ z in U, ‖symmVelGrad w z‖) := by
      dsimp only [L0]; nlinarith [hIw_nn, hIE_nn, hc1, hc2]
    have hmul_le := mul_le_mul_of_nonneg_right hsum_le (norm_nonneg (x - x'))
    linarith
  constructor
  · intro x hx
    calc ‖temamMain U η ε w x‖ ≤ |temamMain U η ε w x 0| + |temamMain U η ε w x 1| :=
          r2_norm_le_sum_abs _
      _ ≤ B0 * ((∫ z in U, ‖w z‖) + ∫ z in U, ‖symmVelGrad w z‖) := by
          linarith [hcomp_bd x hx 0, hcomp_bd x hx 1]
  · intro x hx x' hx'
    calc ‖temamMain U η ε w x - temamMain U η ε w x'‖
        ≤ |temamMain U η ε w x 0 - temamMain U η ε w x' 0| +
          |temamMain U η ε w x 1 - temamMain U η ε w x' 1| := r2_norm_le_sum_abs _
      _ ≤ L0 * ((∫ z in U, ‖w z‖) + ∫ z in U, ‖symmVelGrad w z‖) * ‖x - x'‖ := by
          linarith [hcomp_lip x hx x' hx' 0, hcomp_lip x hx x' hx' 1]

/-- `L¹(U)` tail estimate: for `ε ∈ (0, 1/2]` and smooth `w : ℝ² → ℝ²`,
`∫ x in U, ‖temamTail η ε w x‖ ≤ C₀ * ε * ∫ z in U, ‖symmVelGrad w z‖`, with `C₀` independent of
`w` and `ε`. -/
theorem temamTail_L1_bound {U : Set R2} {x₀ : R2} {ρ : ℝ}
    (hU : IsStarShapedWrtBall U x₀ ρ)
    {η : R2 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη_supp : tsupport η ⊆ Metric.closedBall x₀ (ρ / 2)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∀ (w : R2 → R2), ContDiff ℝ ∞ w →
        ∫ x in U, ‖temamTail η ε w x‖ ≤ C₀ * ε * ∫ z in U, ‖symmVelGrad w z‖ := by
  obtain ⟨R, hR_sub⟩ := hU.isBounded.closure.subset_closedBall x₀
  let D : ℝ := 2 * max R 0 + 1
  have hD_pos : 0 < D := by positivity
  have hcoord_le : ∀ x ∈ U, ∀ y ∈ tsupport η, ∀ j : Fin 2, |x j - y j| ≤ D := by
    intro x hx y hy j
    have hyU : y ∈ U := hU.closedBall_subset
      (Metric.closedBall_subset_closedBall (by linarith [hU.pos_radius]) (hη_supp hy))
    have h1 : ‖x - x₀‖ ≤ max R 0 :=
      (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hR_sub (subset_closure hx)) :
        ‖x - x₀‖ ≤ R).trans (le_max_left R 0)
    have h2 : ‖y - x₀‖ ≤ max R 0 :=
      (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hR_sub (subset_closure hyU)) :
        ‖y - x₀‖ ≤ R).trans (le_max_left R 0)
    calc |x j - y j| ≤ ‖x - y‖ := abs_coord_le_norm (x - y) j
      _ = ‖(x - x₀) - (y - x₀)‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
      _ ≤ D := by dsimp only [D]; linarith
  obtain ⟨_, M1, _, _, hM1, _, _, hpd_bd, _⟩ := exists_eta_bounds hη hηc
  let K : ℝ := 8 * M1 * D ^ 2
  have hK_nn : 0 ≤ K := by positivity
  let C₀ : ℝ := 4 * K * volume.real (tsupport η)
  refine ⟨C₀, by positivity, fun ε hε0 hε1 w hw ↦ ?_⟩
  have hU_meas : MeasurableSet U := hU.isOpen.measurableSet
  have hE_cont : Continuous (fun z : R2 ↦ ‖symmVelGrad w z‖) := continuous_symmVelGrad_norm hw
  have hE_int : IntegrableOn (fun z ↦ ‖symmVelGrad w z‖) U volume :=
    (hE_cont.continuousOn.integrableOn_compact hU.isBounded.isCompact_closure).mono_set
      subset_closure
  have hIE_nn : 0 ≤ ∫ z in U, ‖symmVelGrad w z‖ :=
    setIntegral_nonneg hU_meas fun _ _ ↦ norm_nonneg _
  have hseg_U : ∀ x ∈ U, ∀ y ∈ tsupport η, ∀ t ∈ Icc (1 - ε) 1,
      (1 - t) • y + t • x ∈ U := fun x hx y hy t ht ↦
    hU.segment_mem x hx y
      (Metric.closedBall_subset_closedBall (by linarith [hU.pos_radius]) (hη_supp hy))
      t ⟨by linarith [ht.1], ht.2⟩
  -- Nonnegative kernel `g t y x = ‖symmVelGrad w ((1 - t) • y + t • x)‖`.
  let g : ℝ → R2 → R2 → ℝ := fun t y x ↦ ‖symmVelGrad w ((1 - t) • y + t • x)‖
  have hg_cont : Continuous (fun p : (ℝ × R2) × R2 ↦ g p.1.1 p.1.2 p.2) :=
    hE_cont.comp (((continuous_const.sub (continuous_fst.comp continuous_fst)).smul
      (continuous_snd.comp continuous_fst)).add
      ((continuous_fst.comp continuous_fst).smul continuous_snd))
  -- Pointwise bound: `‖temamTail η ε w x‖ ≤ K * ∫ t in Icc (1 - ε) 1, ∫ y in tsupport η, g t y x`.
  have hpt : ∀ x ∈ U, ‖temamTail η ε w x‖ ≤
      K * ∫ t in Icc (1 - ε) 1, ∫ y in tsupport η, g t y x := by
    intro x hx
    have hcomp : ∀ i : Fin 2, |temamTail η ε w x i| ≤
        (K / 2) * ∫ t in Icc (1 - ε) 1, ∫ y in tsupport η, g t y x := by
      intro i
      have hG_t_cont : ContinuousOn (fun t : ℝ ↦ ∫ y : R2,
          pd i η y * ∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
            symmVelGrad w ((1 - t) • y + t • x) j k) (Icc (1 - ε) 1) := by
        obtain ⟨B, hB⟩ := ((isCompact_Icc (a := 1 - ε) (b := 1)).prod hηc)
          |>.exists_bound_of_continuousOn
            (((hE_cont.comp (((continuous_const.sub continuous_fst).smul continuous_snd).add
              (continuous_fst.smul continuous_const))).const_mul (4 * M1 * D ^ 2)).continuousOn)
        refine continuousOn_of_dominated
          (bound := fun y ↦ (tsupport η).indicator (fun _ ↦ max B 0) y)
          (fun t _ ↦ ((show Continuous fun y : R2 ↦ pd i η y *
              ∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
                symmVelGrad w ((1 - t) • y + t • x) j k by
            have hpd_cd : ContDiff ℝ ∞ (pd i η) :=
              (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff (n := ∞)
                |>.comp (hη.fderiv_right (by simp))
            have hc : ∀ j k : Fin 2, Continuous fun y : R2 ↦
                (x j - y j) * (x k - y k) * symmVelGrad w ((1 - t) • y + t • x) j k :=
              fun j k ↦
                ((continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).mul
                  (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)).mul
                  ((contDiff_symmVelGrad_entry hw j k).continuous.comp
                    ((continuous_id.const_smul (1 - t)).add continuous_const))
            exact hpd_cd.continuous.mul (by
              simp only [Fin.sum_univ_two]
              exact ((hc 0 0).add (hc 0 1)).add ((hc 1 0).add (hc 1 1))))).aestronglyMeasurable)
          (fun t ht ↦ ae_of_all _ fun y ↦ by
            by_cases hy : y ∈ tsupport η
            · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_mul]
              have h1 : |pd i η y| *
                  |∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
                    symmVelGrad w ((1 - t) • y + t • x) j k| ≤
                  (4 * M1 * D ^ 2) * g t y x := by
                calc |pd i η y| * _
                    ≤ M1 * (4 * D ^ 2 * g t y x) :=
                      mul_le_mul (hpd_bd i y)
                        (quad_sum_abs_le hD_pos.le (hcoord_le x hx y hy) _) (abs_nonneg _) hM1
                  _ = (4 * M1 * D ^ 2) * g t y x := by ring
              have h2 : (4 * M1 * D ^ 2) * g t y x ≤ B := by
                simpa [Real.norm_eq_abs, abs_of_nonneg hM1,
                  abs_of_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * M1 * D ^ 2)
                    (norm_nonneg _))] using hB (t, y) ⟨ht, hy⟩
              exact h1.trans (h2.trans (le_max_left B 0))
            · have hf0 : fderiv ℝ η y = 0 :=
                image_eq_zero_of_notMem_tsupport fun h ↦ hy (tsupport_fderiv_subset ℝ h)
              simp [Set.indicator_of_notMem hy, pd, hf0])
          ((integrableOn_const (C := max B 0) hηc.measure_lt_top.ne).integrable_indicator
            hηc.measurableSet)
          (ae_of_all _ fun y ↦ by
            have hc : ∀ j k : Fin 2, Continuous fun t : ℝ ↦
                symmVelGrad w ((1 - t) • y + t • x) j k := fun j k ↦
              (contDiff_symmVelGrad_entry hw j k).continuous.comp
                (((continuous_const.sub continuous_id).smul continuous_const).add
                  (continuous_id.smul continuous_const))
            have hs : Continuous fun t : ℝ ↦
                ∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
                  symmVelGrad w ((1 - t) • y + t • x) j k := by
              simp only [Fin.sum_univ_two]
              exact (((continuous_const.mul (hc 0 0)).add (continuous_const.mul (hc 0 1))).add
                ((continuous_const.mul (hc 1 0)).add (continuous_const.mul (hc 1 1))))
            exact (continuous_const.mul hs).continuousOn)
      have hinner_bd : ∀ t ∈ Icc (1 - ε) 1,
          |∫ y : R2, pd i η y * ∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
            symmVelGrad w ((1 - t) • y + t • x) j k| ≤
            (K / 2) * ∫ y in tsupport η, g t y x := by
        intro t ht
        have hsupp_eq : ∫ y : R2, pd i η y *
              ∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
                symmVelGrad w ((1 - t) • y + t • x) j k =
            ∫ y in tsupport η, pd i η y *
              ∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
                symmVelGrad w ((1 - t) • y + t • x) j k :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
            have hf0 : fderiv ℝ η y = 0 :=
              image_eq_zero_of_notMem_tsupport fun h ↦ hy (tsupport_fderiv_subset ℝ h)
            simp [pd, hf0]).symm
        rw [hsupp_eq]
        have hg_y_c : Continuous (fun y : R2 ↦ g t y x) :=
          hE_cont.comp ((continuous_id.const_smul (1 - t)).add continuous_const)
        have hg_int : IntegrableOn (fun y ↦ g t y x) (tsupport η) volume :=
          hg_y_c.continuousOn.integrableOn_compact hηc
        have hG_int : IntegrableOn (fun y : R2 ↦ pd i η y *
            ∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
              symmVelGrad w ((1 - t) • y + t • x) j k) (tsupport η) volume :=
          integrableOn_of_abs_le
            (by
              have hpd_cd : ContDiff ℝ ∞ (pd i η) :=
                (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff (n := ∞)
                  |>.comp (hη.fderiv_right (by simp))
              have hc : ∀ j k : Fin 2, Continuous fun y : R2 ↦
                  (x j - y j) * (x k - y k) * symmVelGrad w ((1 - t) • y + t • x) j k :=
                fun j k ↦
                  ((continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).mul
                    (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)).mul
                    ((contDiff_symmVelGrad_entry hw j k).continuous.comp
                      ((continuous_id.const_smul (1 - t)).add continuous_const))
              exact hpd_cd.continuous.mul (by
                simp only [Fin.sum_univ_two]
                exact ((hc 0 0).add (hc 0 1)).add ((hc 1 0).add (hc 1 1))))
            (hg_int.const_mul (K / 2)) hηc.measurableSet fun y hy ↦ by
              rw [abs_mul]
              calc |pd i η y| * _
                  ≤ M1 * (4 * D ^ 2 * g t y x) :=
                    mul_le_mul (hpd_bd i y)
                      (quad_sum_abs_le hD_pos.le (hcoord_le x hx y hy) _) (abs_nonneg _) hM1
                _ = (K / 2) * g t y x := by dsimp only [K]; ring
        calc |∫ y in tsupport η, _| ≤ ∫ y in tsupport η, |_| := abs_integral_le_integral_abs _
          _ ≤ ∫ y in tsupport η, (K / 2) * g t y x :=
              setIntegral_mono_on hG_int.abs (hg_int.const_mul _) hηc.measurableSet fun y hy ↦ by
                rw [abs_mul]
                calc |pd i η y| * _
                    ≤ M1 * (4 * D ^ 2 * g t y x) :=
                      mul_le_mul (hpd_bd i y)
                        (quad_sum_abs_le hD_pos.le (hcoord_le x hx y hy) _) (abs_nonneg _) hM1
                  _ = (K / 2) * g t y x := by dsimp only [K]; ring
          _ = (K / 2) * ∫ y in tsupport η, g t y x := integral_const_mul _ _
      have hg_t_cont : ContinuousOn (fun t : ℝ ↦ ∫ y in tsupport η, g t y x) (Icc (1 - ε) 1) := by
        obtain ⟨B, hB⟩ := ((isCompact_Icc (a := 1 - ε) (b := 1)).prod hηc)
          |>.exists_bound_of_continuousOn
            ((hE_cont.comp (((continuous_const.sub continuous_fst).smul continuous_snd).add
              (continuous_fst.smul continuous_const))).continuousOn)
        exact continuousOn_of_dominated
          (bound := fun _ ↦ max B 0)
          (fun t _ ↦ (hE_cont.comp ((continuous_id.const_smul (1 - t)).add
            continuous_const)).aestronglyMeasurable)
          (fun t ht ↦ ae_restrict_of_forall_mem hηc.measurableSet fun y hy ↦
            (hB (t, y) ⟨ht, hy⟩).trans (le_max_left B 0))
          (integrableOn_const hηc.measure_lt_top.ne)
          (ae_restrict_of_forall_mem hηc.measurableSet fun y _ ↦
            (hE_cont.comp (((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const))).continuousOn)
      have hG_int_t : IntegrableOn (fun t : ℝ ↦ ∫ y : R2,
          pd i η y * ∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
            symmVelGrad w ((1 - t) • y + t • x) j k) (Icc (1 - ε) 1) volume :=
        hG_t_cont.integrableOn_compact isCompact_Icc
      have hg_int_t : IntegrableOn (fun t : ℝ ↦ ∫ y in tsupport η, g t y x)
          (Icc (1 - ε) 1) volume :=
        hg_t_cont.integrableOn_compact isCompact_Icc
      dsimp only [temamTail]
      rw [intervalIntegral.integral_of_le (by linarith : 1 - ε ≤ 1),
        ← integral_Icc_eq_integral_Ioc]
      calc |∫ t in Icc (1 - ε) 1, ∫ y : R2, _|
          ≤ ∫ t in Icc (1 - ε) 1, |∫ y : R2, _| := abs_integral_le_integral_abs _
        _ ≤ ∫ t in Icc (1 - ε) 1, (K / 2) * ∫ y in tsupport η, g t y x :=
            setIntegral_mono_on hG_int_t.abs (hg_int_t.const_mul _) measurableSet_Icc hinner_bd
        _ = (K / 2) * ∫ t in Icc (1 - ε) 1, ∫ y in tsupport η, g t y x := integral_const_mul _ _
    calc ‖temamTail η ε w x‖ ≤ |temamTail η ε w x 0| + |temamTail η ε w x 1| :=
          r2_norm_le_sum_abs _
      _ ≤ K * ∫ t in Icc (1 - ε) 1, ∫ y in tsupport η, g t y x := by
          linarith [hcomp 0, hcomp 1]
  -- Swap the order of integration via Tonelli (`lintegral_lintegral_swap`).
  have hRHS_int : IntegrableOn
      (fun x : R2 ↦ ∫ t in Icc (1 - ε) 1, ∫ y in tsupport η, g t y x) U volume :=
    ((continuousOn_double_setIntegral isCompact_Icc hηc hU.isBounded.isCompact_closure
      measurableSet_Icc hηc.measurableSet
      (by simp [Real.volume_Icc] : volume (Icc (1 - ε) 1) < (⊤ : ℝ≥0∞))
      hηc.measure_lt_top hg_cont)
      |>.integrableOn_compact hU.isBounded.isCompact_closure).mono_set subset_closure
  have htail_int : IntegrableOn (fun x : R2 ↦ ‖temamTail η ε w x‖) U volume := by
    have hcont_i : ∀ i : Fin 2, ContinuousOn (fun x : R2 ↦ temamTail η ε w x i) (closure U) := by
      intro i
      let φt : ℝ → R2 → R2 → ℝ := fun t y x ↦
        pd i η y * ∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
          symmVelGrad w ((1 - t) • y + t • x) j k
      have hφt_cont : Continuous (fun p : (ℝ × R2) × R2 ↦ φt p.1.1 p.1.2 p.2) := by
        have hpd_cd : ContDiff ℝ ∞ (pd i η) :=
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff (n := ∞)
            |>.comp (hη.fderiv_right (by simp))
        have hseg : Continuous (fun p : (ℝ × R2) × R2 ↦ (1 - p.1.1) • p.1.2 + p.1.1 • p.2) :=
          ((continuous_const.sub (continuous_fst.comp continuous_fst)).smul
            (continuous_snd.comp continuous_fst)).add
            ((continuous_fst.comp continuous_fst).smul continuous_snd)
        have hc : ∀ j k : Fin 2, Continuous (fun p : (ℝ × R2) × R2 ↦
            (p.2 j - p.1.2 j) * (p.2 k - p.1.2 k) *
              symmVelGrad w ((1 - p.1.1) • p.1.2 + p.1.1 • p.2) j k) := fun j k ↦
          (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd).sub
              ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
                (continuous_snd.comp continuous_fst))
            |>.mul (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd).sub
              ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
                (continuous_snd.comp continuous_fst))))
            |>.mul ((contDiff_symmVelGrad_entry hw j k).continuous.comp hseg)
        refine (hpd_cd.continuous.comp (continuous_snd.comp continuous_fst)).mul ?_
        simp only [Fin.sum_univ_two]
        exact ((hc 0 0).add (hc 0 1)).add ((hc 1 0).add (hc 1 1))
      have heq_t : (fun x : R2 ↦ temamTail η ε w x i) =
          fun x ↦ ∫ t in Icc (1 - ε) 1, ∫ y in tsupport η, φt t y x := by
        ext x; dsimp only [temamTail]
        rw [intervalIntegral.integral_of_le (by linarith : 1 - ε ≤ 1),
          ← integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          have hf0 : fderiv ℝ η y = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hy (tsupport_fderiv_subset ℝ h)
          simp [hf0]).symm
      rw [heq_t]
      exact continuousOn_double_setIntegral isCompact_Icc hηc hU.isBounded.isCompact_closure
        measurableSet_Icc hηc.measurableSet
        (by simp [Real.volume_Icc] : volume (Icc (1 - ε) 1) < (⊤ : ℝ≥0∞))
        hηc.measure_lt_top hφt_cont
    have hcont : ContinuousOn (fun x : R2 ↦ ‖temamTail η ε w x‖) (closure U) := by
      have hsq : (fun x : R2 ↦ ‖temamTail η ε w x‖) =
          fun x ↦ Real.sqrt (temamTail η ε w x 0 ^ 2 + temamTail η ε w x 1 ^ 2) := by
        ext x; rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs]
      rw [hsq]
      exact (((hcont_i 0).pow 2).add ((hcont_i 1).pow 2)).sqrt
    exact (hcont.integrableOn_compact hU.isBounded.isCompact_closure).mono_set subset_closure
  -- Convert the triple integral to `lintegral` and swap using Tonelli.
  have htonelli : ∫ x in U, ∫ t in Icc (1 - ε) 1, ∫ y in tsupport η, g t y x ≤
      4 * ε * volume.real (tsupport η) * ∫ z in U, ‖symmVelGrad w z‖ := by
    have hslice_le : ∀ t ∈ Icc (1 - ε) 1, ∀ y ∈ tsupport η,
        ∫⁻ x in U, ENNReal.ofReal (g t y x) ≤
          ENNReal.ofReal (4 * ∫ z in U, ‖symmVelGrad w z‖) := by
      intro t ht y hy
      have ht_ge : (1 / 2 : ℝ) ≤ t := by linarith [ht.1]
      have ht_pos : 0 < t := by linarith
      have ht_inv_sq : t⁻¹ ^ 2 ≤ 4 := by
        have h1 : t⁻¹ ≤ 2 := by
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) ht_ge
          norm_num at this; exact this
        nlinarith [inv_nonneg.mpr ht_pos.le]
      have hg_x_int : IntegrableOn (fun x ↦ g t y x) U volume := by
        have hc : Continuous (fun x : R2 ↦ g t y x) :=
          hE_cont.comp (continuous_const.add (continuous_id.const_smul t))
        exact (hc.continuousOn.integrableOn_compact hU.isBounded.isCompact_closure).mono_set
          subset_closure
      have hsub_int : ∫ x in U, g t y x ≤ 4 * ∫ z in U, ‖symmVelGrad w z‖ := by
        let H : R2 → ℝ := U.indicator (fun z ↦ ‖symmVelGrad w z‖)
        have hH_le : ∀ x ∈ U, g t y x ≤ H (t • x + (1 - t) • y) := fun x hx ↦ by
          have hmem : t • x + (1 - t) • y ∈ U := by
            simpa [add_comm] using hseg_U x hx y hy t ht
          simp [H, Set.indicator_of_mem hmem, g, add_comm]
        have hH_int : Integrable H volume := hE_int.integrable_indicator hU_meas
        have hcomp_int : Integrable (fun x : R2 ↦ H (t • x + (1 - t) • y)) volume := by
          have hadd : Integrable (fun z : R2 ↦ H ((1 - t) • y + z)) volume :=
            hH_int.comp_add_left ((1 - t) • y)
          have hsm : Integrable (fun x : R2 ↦ H ((1 - t) • y + t • x)) volume :=
            (MeasureTheory.integrable_comp_smul_iff volume (fun z ↦ H ((1 - t) • y + z))
              ht_pos.ne').mpr hadd
          exact hsm.congr (ae_of_all _ fun x ↦ by dsimp only; rw [add_comm])
        calc ∫ x in U, g t y x
            ≤ ∫ x in U, H (t • x + (1 - t) • y) :=
              setIntegral_mono_on hg_x_int hcomp_int.integrableOn hU_meas hH_le
          _ ≤ ∫ x : R2, H (t • x + (1 - t) • y) :=
              setIntegral_le_integral hcomp_int
                (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
          _ = t⁻¹ ^ 2 * ∫ z : R2, H z := integral_comp_affine_R2 H ht_pos.ne' ((1 - t) • y)
          _ = t⁻¹ ^ 2 * ∫ z in U, ‖symmVelGrad w z‖ := by
              rw [integral_indicator hU_meas]
          _ ≤ 4 * ∫ z in U, ‖symmVelGrad w z‖ :=
              mul_le_mul_of_nonneg_right ht_inv_sq hIE_nn
      rw [← ofReal_integral_eq_lintegral_ofReal hg_x_int (ae_of_all _ fun _ ↦ norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hsub_int
    let μt : Measure ℝ := volume.restrict (Icc (1 - ε) 1)
    let μy : Measure R2 := volume.restrict (tsupport η)
    let μx : Measure R2 := volume.restrict U
    have hlint_eq : ENNReal.ofReal (∫ x in U, ∫ t in Icc (1 - ε) 1,
        ∫ y in tsupport η, g t y x) =
        ∫⁻ x, (∫⁻ t, (∫⁻ y, ENNReal.ofReal (g t y x) ∂μy) ∂μt) ∂μx := by
      rw [ofReal_integral_eq_lintegral_ofReal hRHS_int
        (ae_of_all _ fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦
          setIntegral_nonneg hηc.measurableSet fun _ _ ↦ norm_nonneg _)]
      refine lintegral_congr_ae (ae_restrict_of_forall_mem hU_meas fun x _ ↦ ?_)
      have hty_int : IntegrableOn (fun t : ℝ ↦ ∫ y in tsupport η, g t y x)
          (Icc (1 - ε) 1) volume := by
        have hjoint_ty : Continuous (fun p : ℝ × R2 ↦ g p.1 p.2 x) :=
          hE_cont.comp (((continuous_const.sub continuous_fst).smul continuous_snd).add
            (continuous_fst.smul continuous_const))
        obtain ⟨B, hB⟩ := ((isCompact_Icc (a := 1 - ε) (b := 1)).prod hηc)
          |>.exists_bound_of_continuousOn hjoint_ty.continuousOn
        have hcont_t : ContinuousOn (fun t : ℝ ↦ ∫ y in tsupport η, g t y x) (Icc (1 - ε) 1) :=
          continuousOn_of_dominated (bound := fun _ ↦ max B 0)
            (fun t _ ↦ (hE_cont.comp ((continuous_id.const_smul (1 - t)).add
              continuous_const)).aestronglyMeasurable)
            (fun t ht ↦ ae_restrict_of_forall_mem hηc.measurableSet fun y hy ↦
              (hB (t, y) ⟨ht, hy⟩).trans (le_max_left B 0))
            (integrableOn_const hηc.measure_lt_top.ne)
            (ae_restrict_of_forall_mem hηc.measurableSet fun y _ ↦
              (hE_cont.comp (((continuous_const.sub continuous_id).smul continuous_const).add
                (continuous_id.smul continuous_const))).continuousOn)
        exact hcont_t.integrableOn_compact isCompact_Icc
      dsimp only
      rw [ofReal_integral_eq_lintegral_ofReal hty_int
        (ae_of_all _ fun _ ↦ setIntegral_nonneg hηc.measurableSet fun _ _ ↦ norm_nonneg _)]
      refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ ?_)
      have hy_int : IntegrableOn (fun y : R2 ↦ g t y x) (tsupport η) volume := by
        have hc : Continuous (fun y : R2 ↦ g t y x) :=
          hE_cont.comp ((continuous_id.const_smul (1 - t)).add continuous_const)
        exact hc.continuousOn.integrableOn_compact hηc
      exact ofReal_integral_eq_lintegral_ofReal hy_int (ae_of_all _ fun _ ↦ norm_nonneg _)
    have hlint_le : ∫⁻ x, (∫⁻ t, (∫⁻ y, ENNReal.ofReal (g t y x) ∂μy) ∂μt) ∂μx ≤
        ENNReal.ofReal (4 * ε * volume.real (tsupport η) * ∫ z in U, ‖symmVelGrad w z‖) := by
      have hm1 : AEMeasurable (fun p : R2 × ℝ ↦ ∫⁻ y, ENNReal.ofReal (g p.2 y p.1) ∂μy)
          (μx.prod μt) := by
        have hm0 : Measurable (fun q : (R2 × ℝ) × R2 ↦ ENNReal.ofReal (g q.1.2 q.2 q.1.1)) :=
          ENNReal.measurable_ofReal.comp
            (hE_cont.comp (((continuous_const.sub (continuous_snd.comp continuous_fst)).smul
              continuous_snd).add
              ((continuous_snd.comp continuous_fst).smul
                (continuous_fst.comp continuous_fst)))).measurable
        exact hm0.lintegral_prod_right'.aemeasurable
      rw [lintegral_lintegral_swap hm1]
      have hswap_y : ∀ t : ℝ,
          ∫⁻ x, (∫⁻ y, ENNReal.ofReal (g t y x) ∂μy) ∂μx =
            ∫⁻ y, (∫⁻ x, ENNReal.ofReal (g t y x) ∂μx) ∂μy := fun t ↦
        lintegral_lintegral_swap
          (ENNReal.measurable_ofReal.comp
            (hE_cont.comp ((continuous_snd.const_smul (1 - t)).add
              (continuous_fst.const_smul t))).measurable).aemeasurable
      simp_rw [hswap_y]
      calc ∫⁻ t, (∫⁻ y, (∫⁻ x, ENNReal.ofReal (g t y x) ∂μx) ∂μy) ∂μt
          ≤ ∫⁻ _, (∫⁻ _, ENNReal.ofReal (4 * ∫ z in U, ‖symmVelGrad w z‖) ∂μy) ∂μt :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
              lintegral_mono_ae (ae_restrict_of_forall_mem hηc.measurableSet fun y hy ↦
                hslice_le t ht y hy))
        _ = ENNReal.ofReal (4 * ε * volume.real (tsupport η) * ∫ z in U, ‖symmVelGrad w z‖) := by
            simp only [lintegral_const, μy, μt, Measure.restrict_apply_univ, Real.volume_Icc]
            have hvol_ts : volume (tsupport η) = ENNReal.ofReal (volume.real (tsupport η)) := by
              rw [Measure.real, ENNReal.ofReal_toReal hηc.measure_lt_top.ne]
            rw [hvol_ts, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hnn : 0 ≤ 4 * ε * volume.real (tsupport η) * ∫ z in U, ‖symmVelGrad w z‖ := by positivity
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp (hlint_eq ▸ hlint_le)
  calc ∫ x in U, ‖temamTail η ε w x‖
      ≤ ∫ x in U, K * ∫ t in Icc (1 - ε) 1, ∫ y in tsupport η, g t y x :=
        setIntegral_mono_on htail_int (hRHS_int.const_mul K) hU_meas hpt
    _ = K * ∫ x in U, ∫ t in Icc (1 - ε) 1, ∫ y in tsupport η, g t y x := integral_const_mul _ _
    _ ≤ K * (4 * ε * volume.real (tsupport η) * ∫ z in U, ‖symmVelGrad w z‖) :=
        mul_le_mul_of_nonneg_left htonelli hK_nn
    _ = C₀ * ε * ∫ z in U, ‖symmVelGrad w z‖ := by dsimp only [C₀]; ring

end Papers.arxiv_2611_07837
