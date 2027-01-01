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

public import Papers.arxiv_2611_07837.KernelGeometry

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Section 4.4 (Part 2): Boundary Vanishing and Geometry of the Zero-Trace Kernel

Formalizes Proposition 4.2 (`prop:dense_kernel_geometry`) of `arXiv:2611.07837v2`:

* `frontier_eq_zero_of_mem_w1p0_continuous`: on a bounded Lipschitz domain, any `q ∈ W^{1,1}_0(Ω)`
  agreeing a.e. with a `C¹` function `p` on `ℝ²` vanishes everywhere on `frontier Ω`.
* `proposition_4_2_kernel_geometry`: for a bounded connected Lipschitz domain `Ω`, `𝒦₀ = {0}`
  unless `Ω = ball x₀ R` (`R > 0`), in which case `𝒦₀ = span {q₀}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2611_07837

/-! ### 3. Boundary Vanishing of `C¹` Functions in `W^{1,1}_0(Ω)` -/

/-- On a bounded Lipschitz domain `Ω ⊂ ℝ²`, if `q ∈ W^{1,1}_0(Ω)` agrees a.e. with a `C¹`
function `p : ℝ² → ℝ`, then `p` vanishes identically on `frontier Ω`. -/
theorem frontier_eq_zero_of_mem_w1p0_continuous {Ω : Opens R2}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2))
    {q : W1p volume Ω 1} (hq : q ∈ w1p0Submodule volume Ω 1)
    {p : R2 → ℝ} (hp : ContDiff ℝ 1 p)
    (hae : W1p.value q =ᵐ[volume.restrict (Ω : Set R2)] p) :
    ∀ z ∈ frontier (Ω : Set R2), p z = 0 := by
  obtain ⟨_, r₀, M, hL⟩ := isBoundedLipschitzDomain_iff.mp hΩ
  obtain ⟨_, hr₀, hM, _, hcharts⟩ := hasLipschitzBoundary_iff.mp hL
  intro z hz
  obtain ⟨C, hC_center, hC_zero, hC_lip, hC_match⟩ := hcharts z hz
  -- Approximate `q` in `W^{1,1}(Ω)` by test functions `φ_n ∈ 𝓓(Ω, ℝ)`.
  have hq_cl : q ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 1)) := by
    rwa [← coe_w1p0Submodule]
  rw [mem_closure_iff_seq_limit] at hq_cl
  obtain ⟨u_seq, hu_mem, hu_tend⟩ := hq_cl
  have hu_ex : ∀ n, ∃ φ : 𝓓(Ω, ℝ), W1p.ofTestFunctionₗ volume Ω 1 φ = u_seq n :=
    fun n ↦ Set.mem_range.mp (hu_mem n)
  choose φ hφ using hu_ex
  have hL1_val : Tendsto (fun n ↦ ∫ x in (Ω : Set R2), |φ n x - p x|) atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ W1p.value (u_seq n)) atTop (𝓝 (W1p.value q)) := by
      have h := (W1p.valueL.continuous.tendsto q).comp hu_tend
      simpa [Function.comp_def] using h
    have hnorm : Tendsto (fun n ↦ ‖W1p.value (u_seq n) - W1p.value q‖) atTop (𝓝 0) := by
      simpa [tendsto_iff_norm_sub_tendsto_zero] using ht
    refine hnorm.congr fun n ↦ ?_
    have heq : (W1p.value (u_seq n) - W1p.value q : Lp ℝ 1 _) =ᵐ[volume.restrict (Ω : Set R2)]
        fun x ↦ φ n x - p x := by
      filter_upwards [Lp.coeFn_sub (W1p.value (u_seq n)) (W1p.value q),
        TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 1 (φ n), hae] with x hs h1 h2
      rw [hs, Pi.sub_apply, ← hφ n, W1p.value_ofTestFunctionₗ, h1, h2]
    have hmeas : AEStronglyMeasurable (fun x ↦ φ n x - p x) (volume.restrict (Ω : Set R2)) :=
      ((φ n).continuous.sub hp.continuous).aestronglyMeasurable
    rw [Lp.norm_def, eLpNorm_congr_ae heq, eLpNorm_one_eq_lintegral_eNorm hmeas,
      ← integral_norm_eq_lintegral_eNorm hmeas]
    simp [Real.norm_eq_abs]
  have hL1_grad : Tendsto (fun n ↦ ∫ x in (Ω : Set R2), ‖fderiv ℝ (φ n : R2 → ℝ) x -
      fderiv ℝ p x‖) atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ W1p.gradient (u_seq n)) atTop (𝓝 (W1p.gradient q)) := by
      have h := (W1p.gradientL.continuous.tendsto q).comp hu_tend
      simpa [Function.comp_def] using h
    have hnorm : Tendsto (fun n ↦ ‖W1p.gradient (u_seq n) - W1p.gradient q‖) atTop (𝓝 0) := by
      simpa [tendsto_iff_norm_sub_tendsto_zero] using ht
    have hgrad_p : W1p.gradient q =ᵐ[volume.restrict (Ω : Set R2)] gradient p := by
      have hloc_g : LocallyIntegrableOn (fderiv ℝ p) Ω volume :=
        (hp.continuous_fderiv (by simp)).locallyIntegrable.locallyIntegrableOn _
      have hw1 : HasWeakFDerivOn volume Ω p (fderiv ℝ p) :=
        TauCeti.hasWeakFDerivOn_of_differentiableOn hloc_g
          (fun x _ ↦ hp.differentiable (by simp) x)
      have hw2 : HasWeakFDerivOn volume Ω p (fun x ↦ innerSL ℝ (W1p.gradient q x)) :=
        (W1p.hasWeakFDerivOn q).congr_ae hae
      have hfd_ae := hw2.ae_eq hw1
      filter_upwards [hfd_ae] with x hx
      apply ext_inner_right ℝ
      intro v
      have := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L v) hx
      simpa [innerSL_apply_apply, gradient, InnerProductSpace.toDual_symm_apply] using this
    refine hnorm.congr fun n ↦ ?_
    have heq : (W1p.gradient (u_seq n) - W1p.gradient q : Lp R2 1 _) =ᵐ[
        volume.restrict (Ω : Set R2)] fun x ↦ gradient (φ n : R2 → ℝ) x - gradient p x := by
      filter_upwards [Lp.coeFn_sub (W1p.gradient (u_seq n)) (W1p.gradient q),
        TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 1 (φ n), hgrad_p]
        with x hs h1 h2
      rw [hs, Pi.sub_apply, ← hφ n, W1p.gradient_ofTestFunctionₗ, h1, h2]
    have hnorm_eq : ∀ x : R2, ‖gradient (φ n : R2 → ℝ) x - gradient p x‖ =
        ‖fderiv ℝ (φ n : R2 → ℝ) x - fderiv ℝ p x‖ := by
      intro x
      have h1 : gradient (φ n : R2 → ℝ) x - gradient p x =
          (InnerProductSpace.toDual ℝ R2).symm (fderiv ℝ (φ n : R2 → ℝ) x - fderiv ℝ p x) := by
        simp [gradient]
      rw [h1, LinearIsometryEquiv.norm_map]
    have hmeas : AEStronglyMeasurable (fun x ↦ gradient (φ n : R2 → ℝ) x - gradient p x)
        (volume.restrict (Ω : Set R2)) := by
      have hc : Continuous (fun x : R2 ↦
          (InnerProductSpace.toDual ℝ R2).symm (fderiv ℝ (φ n : R2 → ℝ) x - fderiv ℝ p x)) :=
        (InnerProductSpace.toDual ℝ R2).symm.continuous.comp
          (((φ n).contDiff.continuous_fderiv (by simp)).sub (hp.continuous_fderiv (by simp)))
      exact hc.aestronglyMeasurable.congr (ae_of_all _ fun x ↦ by simp [gradient])
    rw [Lp.norm_def, eLpNorm_congr_ae heq, eLpNorm_one_eq_lintegral_eNorm hmeas,
      ← integral_norm_eq_lintegral_eNorm hmeas]
    exact integral_congr_ae (ae_of_all _ hnorm_eq)
  -- Prove `|p z| ≤ ε` for every `ε > 0`.
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
  rw [zero_add]
  have hcont_p : ContinuousAt p z := hp.continuous.continuousAt
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp
    (hcont_p.eventually (Metric.ball_mem_nhds (p z) (half_pos hε)))
  -- Choose a bound `G` on `‖fderiv ℝ p‖` on `closedBall z ρ`.
  obtain ⟨G, hG⟩ := (isCompact_closedBall z ρ).exists_bound_of_continuousOn
    (hp.continuous_fderiv (by simp)).continuousOn
  have hG_nn : 0 ≤ G := le_trans (norm_nonneg _) (hG z (Metric.mem_closedBall_self hρ_pos.le))
  -- Pick `δ > 0` small enough that `G * δ ≤ ε`, and `a > 0` small enough that the
  -- chart box `{|y₀| < a, |y₁| < M*a + 2*δ}` fits inside `ball z (min r₀ ρ)`.
  let R := min r₀ ρ
  have hR_pos : 0 < R := lt_min hr₀ hρ_pos
  let δ := min (R / 4) (ε / (2 * (G + 1)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  let a := min (R / 4) (δ / (2 * (M + 1)))
  have ha_pos : 0 < a := lt_min (by linarith) (by positivity)
  have hMa : M * a ≤ δ / 2 := by
    calc M * a ≤ M * (δ / (2 * (M + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
      _ ≤ (M + 1) * (δ / (2 * (M + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = δ / 2 := by field_simp
  -- Chart isometry map `Φ (y₀, y₁) := C.fromCoord (mkR2 y₀ y₁)`.
  let Φ : R2 → R2 := fun y ↦ C.fromCoord y
  have hΦ_norm : ∀ y : R2, dist (Φ y) z = ‖y‖ := by
    intro y
    have hz0 : z = C.fromCoord 0 := by
      simp [← hC_center, BoundaryGraphChart.fromCoord_apply]
    rw [hz0]
    simp only [Φ, BoundaryGraphChart.fromCoord_apply, map_zero, add_zero,
      dist_eq_norm, add_sub_cancel_left, C.rotation.symm.norm_map]
  have hΦ_mp : MeasurePreserving Φ volume volume := by
    have h1 : MeasurePreserving (fun y : R2 ↦ C.rotation.symm y) volume volume :=
      C.rotation.symm.measurePreserving
    have h2 : MeasurePreserving (fun y : R2 ↦ C.center + y) volume volume :=
      measurePreserving_add_left volume C.center
    have hrew : Φ = (fun y : R2 ↦ C.center + y) ∘ (fun y : R2 ↦ C.rotation.symm y) :=
      funext fun y ↦ C.fromCoord_apply y
    rw [hrew]; exact h2.comp h1
  -- On the upper box `U = {(y₀, ψ(y₀) + t) | y₀ ∈ (-a, a), t ∈ (0, δ)}`, points lie in
  -- `Ω ∩ ball z R`.
  have hbox_mem : ∀ y₀ ∈ Ioo (-a) a, ∀ t ∈ Ioo 0 δ,
      Φ (mkR2 y₀ (C.profile (EuclideanSpace.single 0 y₀) + t)) ∈ (Ω : Set R2) ∧
      Φ (mkR2 y₀ (C.profile (EuclideanSpace.single 0 y₀) + t)) ∈ Metric.ball z R := by
    intro y₀ hy₀ t ht
    have hψ_bd : |C.profile (EuclideanSpace.single 0 y₀)| ≤ M * a := by
      have := hC_lip (EuclideanSpace.single 0 y₀) 0
      rw [hC_zero, sub_zero, sub_zero] at this
      have hn : ‖(EuclideanSpace.single 0 y₀ : EuclideanSpace ℝ (Fin 1))‖ = |y₀| := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
        simp [Real.sqrt_sq_eq_abs]
      rw [hn] at this
      exact this.trans (mul_le_mul_of_nonneg_left (abs_lt.mpr hy₀).le hM.le)
    have hnorm_y : ‖mkR2 y₀ (C.profile (EuclideanSpace.single 0 y₀) + t)‖ < R := by
      have h0_lt : |y₀| < R / 4 := (abs_lt.mpr hy₀).trans_le (min_le_left _ _)
      have h1_lt : |C.profile (EuclideanSpace.single 0 y₀) + t| < 2 * δ := by
        calc |C.profile (EuclideanSpace.single 0 y₀) + t|
            ≤ |C.profile (EuclideanSpace.single 0 y₀)| + |t| := abs_add_le _ _
          _ ≤ M * a + δ := add_le_add hψ_bd (by rw [abs_of_pos ht.1]; exact ht.2.le)
          _ ≤ δ / 2 + δ := by linarith [hMa]
          _ < 2 * δ := by linarith
      have hδ_lt : 2 * δ ≤ R / 2 := by
        have := min_le_left (R / 4) (ε / (2 * (G + 1))); linarith
      rw [← sq_lt_sq₀ (norm_nonneg _) hR_pos.le, norm_sq_mkR2]
      nlinarith [abs_lt.mp h0_lt, abs_lt.mp (h1_lt.trans_le hδ_lt), sq_abs y₀,
        sq_abs (C.profile (EuclideanSpace.single 0 y₀) + t)]
    have hball : Φ (mkR2 y₀ (C.profile (EuclideanSpace.single 0 y₀) + t)) ∈ Metric.ball z R := by
      rw [Metric.mem_ball, hΦ_norm]; exact hnorm_y
    have hball_r0 : Φ (mkR2 y₀ (C.profile (EuclideanSpace.single 0 y₀) + t)) ∈
        Metric.ball C.center r₀ := by
      rw [hC_center]; exact Metric.ball_subset_ball (min_le_left _ _) hball
    have hΩ_mem : Φ (mkR2 y₀ (C.profile (EuclideanSpace.single 0 y₀) + t)) ∈ (Ω : Set R2) := by
      have hcyl : mkR2 y₀ (C.profile (EuclideanSpace.single 0 y₀) + t) ∈
          boundaryCylinder 2 r₀ M := by
        have := C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hball_r0
        simpa [Φ, BoundaryGraphChart.toCoord_fromCoord] using this
      have hset : C.toCoord '' (Ω : Set R2) ∩ boundaryCylinder 2 r₀ M =
          {y | y ∈ boundaryCylinder 2 r₀ M ∧ C.profile (tangentialCoord y) < verticalCoord y} :=
        (BoundaryGraphChart.matchesCylinder_iff.mp hC_match).1
      have hmem_rhs : mkR2 y₀ (C.profile (EuclideanSpace.single 0 y₀) + t) ∈
          C.toCoord '' (Ω : Set R2) ∩ boundaryCylinder 2 r₀ M := by
        rw [hset]
        refine ⟨hcyl, ?_⟩
        have hmk : mkR2 y₀ (C.profile (EuclideanSpace.single 0 y₀) + t) =
            @euclideanSplitJoin 2 (EuclideanSpace.single 0 y₀)
              (C.profile (EuclideanSpace.single 0 y₀) + t) := by
          ext i; fin_cases i <;> simp [euclideanSplitJoin_apply]
        have htan : tangentialCoord (mkR2 y₀ (C.profile (EuclideanSpace.single 0 y₀) + t)) =
            EuclideanSpace.single 0 y₀ := by
          rw [hmk]; exact tangentialCoord_euclideanSplitJoin _ _
        have hver : verticalCoord (mkR2 y₀ (C.profile (EuclideanSpace.single 0 y₀) + t)) =
            C.profile (EuclideanSpace.single 0 y₀) + t := by
          rw [hmk]; exact verticalCoord_euclideanSplitJoin (by norm_num) _ _
        rw [htan, hver]; linarith [ht.1]
      exact (C.mem_image_toCoord.mp hmem_rhs.1)
    exact ⟨hΩ_mem, hball⟩
  -- For every `n`, 1D FTC from `s = ψ(y₀)` (where `φ_n = 0`) to `s = ψ(y₀) + t` yields:
  -- `|φ_n(Φ(y₀, ψ(y₀) + t))| ≤ ∫_{s ∈ (0, δ)} ‖fderiv (φ_n)(Φ(y₀, ψ(y₀) + s))‖ ds`.
  have hftc_n : ∀ (n : ℕ), ∀ y₀ ∈ Ioo (-a) a, ∀ t ∈ Ioo 0 δ,
      |φ n (Φ (mkR2 y₀ (C.profile (EuclideanSpace.single 0 y₀) + t)))| ≤
        ∫ s in Ioo 0 δ,
          ‖fderiv ℝ (φ n : R2 → ℝ) (Φ (mkR2 y₀ (C.profile (EuclideanSpace.single 0 y₀) + s)))‖ := by
    intro n y₀ hy₀ t ht
    let ψ₀ := C.profile (EuclideanSpace.single 0 y₀)
    let γ : ℝ → ℝ := fun s ↦ φ n (Φ (mkR2 y₀ (ψ₀ + s)))
    have hγ0 : γ 0 = 0 := by
      have hfr : Φ (mkR2 y₀ ψ₀) ∈ frontier (Ω : Set R2) := by
        have := C.graphPoint_mem_frontier (by norm_num) hr₀ hM.le hC_zero hC_lip hC_match
          (y' := EuclideanSpace.single 0 y₀) (by
            have hn : ‖(EuclideanSpace.single 0 y₀ : EuclideanSpace ℝ (Fin 1))‖ = |y₀| := by
              rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
              simp [Real.sqrt_sq_eq_abs]
            rw [hn]
            exact (abs_lt.mpr hy₀).trans_le ((min_le_left _ _).trans
              (by linarith [min_le_left r₀ ρ])))
        convert this using 2
        ext i; fin_cases i <;> simp [euclideanSplitJoin_apply, ψ₀]
      have hnot : Φ (mkR2 y₀ ψ₀) ∉ (Ω : Set R2) := fun h ↦
        hfr.2 (Ω.isOpen.interior_eq.symm ▸ h)
      have hnot_ts : Φ (mkR2 y₀ ψ₀) ∉ tsupport (φ n : R2 → ℝ) :=
        fun h ↦ hnot ((φ n).tsupport_subset h)
      simpa [γ] using image_eq_zero_of_notMem_tsupport hnot_ts
    have hγ_deriv : ∀ s : ℝ,
        HasDerivAt γ (fderiv ℝ (φ n : R2 → ℝ) (Φ (mkR2 y₀ (ψ₀ + s)))
          (C.rotation.symm (EuclideanSpace.single 1 1))) s := by
      intro s
      have hlin : HasDerivAt (fun τ : ℝ ↦ Φ (mkR2 y₀ (ψ₀ + τ)))
          (C.rotation.symm (EuclideanSpace.single 1 1)) s := by
        have heq : (fun τ : ℝ ↦ Φ (mkR2 y₀ (ψ₀ + τ))) =
            fun τ : ℝ ↦ C.center + C.rotation.symm (mkR2 y₀ ψ₀) +
              τ • C.rotation.symm (EuclideanSpace.single 1 1) := by
          funext τ
          have : mkR2 y₀ (ψ₀ + τ) = mkR2 y₀ ψ₀ + τ • EuclideanSpace.single 1 (1 : ℝ) := by
            ext i; fin_cases i <;> simp
          simp [Φ, BoundaryGraphChart.fromCoord_apply, this, add_assoc]
        rw [heq]
        simpa using ((hasDerivAt_id s).smul_const
          (C.rotation.symm (EuclideanSpace.single 1 1))).const_add
          (C.center + C.rotation.symm (mkR2 y₀ ψ₀))
      exact ((φ n).contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hlin
    have hγ_eq : γ t = ∫ s in (0 : ℝ)..t,
        fderiv ℝ (φ n : R2 → ℝ) (Φ (mkR2 y₀ (ψ₀ + s)))
          (C.rotation.symm (EuclideanSpace.single 1 1)) := by
      have hcont_line : Continuous (fun s : ℝ ↦ Φ (mkR2 y₀ (ψ₀ + s))) := by
        have h1 : (fun s : ℝ ↦ Φ (mkR2 y₀ (ψ₀ + s))) =
            fun s : ℝ ↦ C.center + C.rotation.symm (mkR2 y₀ ψ₀) +
              s • C.rotation.symm (EuclideanSpace.single 1 (1 : ℝ)) := by
          funext s
          have : mkR2 y₀ (ψ₀ + s) = mkR2 y₀ ψ₀ + s • EuclideanSpace.single 1 (1 : ℝ) := by
            ext i; fin_cases i <;> simp
          simp [Φ, BoundaryGraphChart.fromCoord_apply, this, add_assoc]
        rw [h1]; exact continuous_const.add (continuous_id.smul continuous_const)
      have hcont : Continuous fun s : ℝ ↦
          fderiv ℝ (φ n : R2 → ℝ) (Φ (mkR2 y₀ (ψ₀ + s)))
            (C.rotation.symm (EuclideanSpace.single 1 1)) :=
        (((φ n).contDiff.continuous_fderiv (by simp)).comp hcont_line).clm_apply continuous_const
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hγ_deriv s)
        (hcont.intervalIntegrable _ _), hγ0, sub_zero]
    rw [show φ n (Φ (mkR2 y₀ (ψ₀ + t))) = γ t from rfl, hγ_eq,
      intervalIntegral.integral_of_le ht.1.le]
    have hnorm_e1 : ‖C.rotation.symm (EuclideanSpace.single 1 (1 : ℝ))‖ = 1 := by
      simp [C.rotation.symm.norm_map]
    have hcont_line : Continuous (fun s : ℝ ↦ Φ (mkR2 y₀ (ψ₀ + s))) := by
      have h1 : (fun s : ℝ ↦ Φ (mkR2 y₀ (ψ₀ + s))) =
          fun s : ℝ ↦ C.center + C.rotation.symm (mkR2 y₀ ψ₀) +
            s • C.rotation.symm (EuclideanSpace.single 1 (1 : ℝ)) := by
        funext s
        have : mkR2 y₀ (ψ₀ + s) = mkR2 y₀ ψ₀ + s • EuclideanSpace.single 1 (1 : ℝ) := by
          ext i; fin_cases i <;> simp
        simp [Φ, BoundaryGraphChart.fromCoord_apply, this, add_assoc]
      rw [h1]; exact continuous_const.add (continuous_id.smul continuous_const)
    calc |∫ s in Ioc 0 t,
            fderiv ℝ (φ n : R2 → ℝ) (Φ (mkR2 y₀ (ψ₀ + s)))
              (C.rotation.symm (EuclideanSpace.single 1 1))|
        ≤ ∫ s in Ioc 0 t,
            ‖fderiv ℝ (φ n : R2 → ℝ) (Φ (mkR2 y₀ (ψ₀ + s)))
              (C.rotation.symm (EuclideanSpace.single 1 1))‖ :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc 0 t,
            ‖fderiv ℝ (φ n : R2 → ℝ) (Φ (mkR2 y₀ (ψ₀ + s)))‖ := by
          refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun s _ ↦ ?_
          · exact ((((φ n).contDiff.continuous_fderiv (by simp)).comp hcont_line).clm_apply
              continuous_const).norm.integrableOn_Ioc
          · exact (((φ n).contDiff.continuous_fderiv (by simp)).comp
              hcont_line).norm.integrableOn_Ioc
          · exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [hnorm_e1, mul_one])
      _ ≤ ∫ s in Ioo 0 δ,
            ‖fderiv ℝ (φ n : R2 → ℝ) (Φ (mkR2 y₀ (ψ₀ + s)))‖ := by
          rw [integral_Ioc_eq_integral_Ioo]
          refine setIntegral_mono_set ?_ (ae_of_all _ fun _ ↦ norm_nonneg _)
            (ae_of_all _ (Ioo_subset_Ioo_right ht.2.le))
          exact ((((φ n).contDiff.continuous_fderiv (by simp)).comp hcont_line).norm
            |>.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  -- Integrate `hftc_n` over `y₀ ∈ (-a, a)` and `t ∈ (0, δ)`, change variables to `Ω`,
  -- and pass to the limit `n → ∞`.
  let U : Set R2 := {x | x 0 ∈ Ioo (-a) a ∧
    x 1 ∈ Ioo (C.profile (EuclideanSpace.single 0 (x 0)))
      (C.profile (EuclideanSpace.single 0 (x 0)) + δ)}
  have hU_meas : MeasurableSet U := by
    have hψ_cont : Continuous (fun x : R2 ↦ C.profile (EuclideanSpace.single 0 (x 0))) := by
      have hlip_c : Continuous C.profile :=
        (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun a b ↦ by
          simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le]
            using hC_lip a b).continuous
      have hcs :
          Continuous (fun t : ℝ ↦ (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 1))) := by
        have h : (fun t : ℝ ↦ (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 1))) =
            fun t : ℝ ↦ t • EuclideanSpace.single 0 (1 : ℝ) := funext fun t ↦ by
          ext i; fin_cases i; simp
        rw [h]; exact continuous_id.smul continuous_const
      exact hlip_c.comp (hcs.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)
    exact (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).measurableSet.inter
      ((isOpen_lt hψ_cont (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
          (hψ_cont.add continuous_const))).measurableSet
  have hΦU_sub : Φ '' U ⊆ (Ω : Set R2) ∩ Metric.ball z R := by
    rintro _ ⟨y, ⟨hy0, hy1⟩, rfl⟩
    have ht : y 1 - C.profile (EuclideanSpace.single 0 (y 0)) ∈ Ioo 0 δ :=
      ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
    have hy_eq : y = mkR2 (y 0) (C.profile (EuclideanSpace.single 0 (y 0)) +
        (y 1 - C.profile (EuclideanSpace.single 0 (y 0)))) := by
      ext i; fin_cases i <;> simp
    rw [hy_eq]
    exact hbox_mem (y 0) hy0 _ ht
  have hΦU_meas : MeasurableSet (Φ '' U) := by
    let e := C.rotation.symm.toHomeomorph.trans (Homeomorph.addLeft C.center)
    have hrew : Φ = (e : R2 → R2) := funext fun y ↦ C.fromCoord_apply y
    rw [hrew]
    exact e.measurableEmbedding.measurableSet_image.mpr hU_meas
  let eR2 : ℝ × ℝ ≃ᵐ R2 :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have heR2_mp : MeasurePreserving eR2 (volume.prod volume) volume :=
    ((MeasureTheory.volume_preserving_finTwoArrow ℝ).symm).trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have hcs_single :
      Continuous (fun r : ℝ ↦ (EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin 1))) := by
    have h : (fun r : ℝ ↦ (EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin 1))) =
        fun r : ℝ ↦ r • EuclideanSpace.single 0 (1 : ℝ) := funext fun r ↦ by
      ext i; fin_cases i; simp
    rw [h]; exact continuous_id.smul continuous_const
  have hvol_U : volume U = ENNReal.ofReal (2 * a * δ) := by
    have hset : eR2 ⁻¹' U = {p : ℝ × ℝ | p.1 ∈ Ioo (-a) a ∧
        p.2 ∈ Ioo (C.profile (EuclideanSpace.single 0 p.1))
          (C.profile (EuclideanSpace.single 0 p.1) + δ)} := by
      ext p; simp [eR2, U]
    rw [← heR2_mp.measure_preimage hU_meas.nullMeasurableSet, hset,
      Measure.prod_apply (by
        have hψ_c : Continuous (fun r : ℝ ↦ C.profile (EuclideanSpace.single 0 r)) :=
          (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun u v ↦ by
            simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le]
              using hC_lip u v).continuous.comp hcs_single
        exact (isOpen_Ioo.preimage continuous_fst).measurableSet.inter
          ((isOpen_lt (hψ_c.comp continuous_fst) continuous_snd).inter
            (isOpen_lt continuous_snd
              ((hψ_c.comp continuous_fst).add continuous_const))).measurableSet)]
    have hslice : ∀ y₀ : ℝ,
        volume {t : ℝ | y₀ ∈ Ioo (-a) a ∧ t ∈ Ioo (C.profile (EuclideanSpace.single 0 y₀))
          (C.profile (EuclideanSpace.single 0 y₀) + δ)} =
        (Ioo (-a) a).indicator (fun _ ↦ ENNReal.ofReal δ) y₀ := by
      intro y₀
      by_cases hy : y₀ ∈ Ioo (-a) a
      · simp only [hy, true_and, Set.indicator_of_mem hy, Set.ofPred_mem_eq, Real.volume_Ioo,
          add_sub_cancel_left]
      · simp [hy]
    rw [show (fun y₀ : ℝ ↦ volume (Prod.mk y₀ ⁻¹' {p : ℝ × ℝ | p.1 ∈ Ioo (-a) a ∧
        p.2 ∈ Ioo (C.profile (EuclideanSpace.single 0 p.1))
          (C.profile (EuclideanSpace.single 0 p.1) + δ)})) =
        (Ioo (-a) a).indicator (fun _ ↦ ENNReal.ofReal δ) from funext hslice]
    rw [lintegral_indicator measurableSet_Ioo, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hvol_ΦU : volume (Φ '' U) = ENNReal.ofReal (2 * a * δ) := by
    let e := C.rotation.symm.toHomeomorph.trans (Homeomorph.addLeft C.center)
    have hrew : Φ = (e : R2 → R2) := funext fun y ↦ C.fromCoord_apply y
    rw [← hΦ_mp.measure_preimage hΦU_meas.nullMeasurableSet,
      show Φ ⁻¹' (Φ '' U) = U from by rw [hrew]; exact e.injective.preimage_image U, hvol_U]
  -- Fubini inequality for each `n`
  have hmain_n : ∀ n : ℕ,
      ∫ x in Φ '' U, |φ n x| ≤ δ * ∫ x in Φ '' U, ‖fderiv ℝ (φ n : R2 → ℝ) x‖ := by
    intro n
    have hchange : ∀ (f : R2 → ℝ), ∫ x in Φ '' U, f x = ∫ y in U, f (Φ y) := by
      intro f
      let e := C.rotation.symm.toHomeomorph.trans (Homeomorph.addLeft C.center)
      have hrew : Φ = (e : R2 → R2) := funext fun y ↦ C.fromCoord_apply y
      exact hΦ_mp.setIntegral_image_emb (hrew.symm ▸ e.measurableEmbedding) f U
    rw [hchange (fun x ↦ |φ n x|), hchange (fun x ↦ ‖fderiv ℝ (φ n : R2 → ℝ) x‖)]
    have hset : eR2 ⁻¹' U = {p : ℝ × ℝ | p.1 ∈ Ioo (-a) a ∧
        p.2 ∈ Ioo (C.profile (EuclideanSpace.single 0 p.1))
          (C.profile (EuclideanSpace.single 0 p.1) + δ)} := by
      ext p; simp [eR2, U]
    have hψ_c : Continuous (fun r : ℝ ↦ C.profile (EuclideanSpace.single 0 r)) :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun u v ↦ by
        simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le]
          using hC_lip u v).continuous.comp hcs_single
    have hΦ_c : Continuous Φ := by
      have hrew : Φ = fun y : R2 ↦ C.center + C.rotation.symm y :=
        funext fun y ↦ C.fromCoord_apply y
      rw [hrew]; exact continuous_const.add C.rotation.symm.continuous
    have heR2_mk : ∀ a' b' : ℝ, eR2 (a', b') = mkR2 a' b' := fun a' b' ↦ by
      ext i; fin_cases i
      · simp [eR2, mkR2_apply_zero]
      · simp [eR2, mkR2_apply_one]
    have hmk_c : Continuous (fun p : ℝ × ℝ ↦ mkR2 p.1 p.2) := by
      have heq : (fun p : ℝ × ℝ ↦ mkR2 p.1 p.2) = fun p ↦ p.1 • (EuclideanSpace.single 0 1 : R2) +
          p.2 • (EuclideanSpace.single 1 1 : R2) := by
        ext p i; fin_cases i
        · simp [mkR2_apply_zero]
        · simp [mkR2_apply_one]
      rw [heq]
      exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    have hchg2 : ∀ g : R2 → ℝ, IntegrableOn g U volume → ∫ y in U, g y =
        ∫ y₀ in Ioo (-a) a,
          ∫ s in Ioo (C.profile (EuclideanSpace.single 0 y₀))
            (C.profile (EuclideanSpace.single 0 y₀) + δ), g (mkR2 y₀ s) := by
      intro g hg
      have hS_meas : MeasurableSet (eR2 ⁻¹' U) := by
        rw [hset]
        exact (isOpen_Ioo.preimage continuous_fst).measurableSet.inter
          ((isOpen_lt (hψ_c.comp continuous_fst) continuous_snd).inter
            (isOpen_lt continuous_snd
              ((hψ_c.comp continuous_fst).add continuous_const))).measurableSet
      have hint_prod : Integrable ((eR2 ⁻¹' U).indicator (fun p : ℝ × ℝ ↦ g (eR2 p)))
          (volume.prod volume) :=
        (heR2_mp.integrable_comp_of_integrable (hg.integrable_indicator hU_meas)).congr
          (ae_of_all _ fun p ↦ by
            simp [Function.comp_apply, Set.indicator, Set.mem_preimage])
      rw [← heR2_mp.setIntegral_preimage_emb eR2.measurableEmbedding g U,
        ← integral_indicator hS_meas, integral_prod _ hint_prod]
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun y₀ ↦ ?_)
      by_cases hy : y₀ ∈ Ioo (-a) a
      · rw [Set.indicator_of_mem hy, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        by_cases hs : s ∈ Ioo (C.profile (EuclideanSpace.single 0 y₀))
            (C.profile (EuclideanSpace.single 0 y₀) + δ)
        · have hmem : (y₀, s) ∈ eR2 ⁻¹' U := by rw [hset]; exact ⟨hy, hs⟩
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hs, heR2_mk]
        · have hnot : (y₀, s) ∉ eR2 ⁻¹' U := by rw [hset]; exact fun h ↦ hs h.2
          simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hs]
      · rw [Set.indicator_of_notMem hy]
        refine integral_eq_zero_of_ae (ae_of_all _ fun s ↦ ?_)
        have hnot : (y₀, s) ∉ eR2 ⁻¹' U := by rw [hset]; exact fun h ↦ hy h.1
        simp [Set.indicator_of_notMem hnot]
    have hU_bdd : Bornology.IsBounded U := by
      refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨a + M * a + δ, fun y ⟨hy0, hy1⟩ ↦ ?_⟩
      have hψ_bd : |C.profile (EuclideanSpace.single 0 (y 0))| ≤ M * a := by
        have := hC_lip (EuclideanSpace.single 0 (y 0)) 0
        rw [hC_zero, sub_zero, sub_zero] at this
        have hn : ‖(EuclideanSpace.single 0 (y 0) : EuclideanSpace ℝ (Fin 1))‖ = |y 0| := by
          rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
          simp [Real.sqrt_sq_eq_abs]
        rw [hn] at this
        exact this.trans (mul_le_mul_of_nonneg_left (abs_lt.mpr hy0).le hM.le)
      rw [Metric.mem_closedBall, dist_zero_right]
      have h0 : |y 0| ≤ a := (abs_lt.mpr hy0).le
      have h1 : |y 1| ≤ M * a + δ := by
        rw [abs_le]
        constructor <;> linarith [hy1.1, hy1.2, (abs_le.mp hψ_bd).1, (abs_le.mp hψ_bd).2]
      calc ‖y‖ ≤ |y 0| + |y 1| := by
            rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
            simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
            have ha0 : 0 ≤ |y 0| := abs_nonneg _
            have ha1 : 0 ≤ |y 1| := abs_nonneg _
            nlinarith [sq_abs (y 0), sq_abs (y 1)]
        _ ≤ a + M * a + δ := by linarith
    have hint1 : IntegrableOn (fun y ↦ |φ n (Φ y)|) U volume :=
      (((φ n).continuous.abs.comp hΦ_c).continuousOn.integrableOn_compact
        hU_bdd.isCompact_closure).mono_set subset_closure
    have hint2 : IntegrableOn (fun y ↦ ‖fderiv ℝ (φ n : R2 → ℝ) (Φ y)‖) U volume :=
      ((((φ n).contDiff.continuous_fderiv (by simp)).norm.comp
        hΦ_c).continuousOn.integrableOn_compact
        hU_bdd.isCompact_closure).mono_set subset_closure
    have hjoint_c : ∀ (f : R2 → ℝ), Continuous f →
        Continuous fun p : ℝ × ℝ ↦
          f (Φ (mkR2 p.1 (C.profile (EuclideanSpace.single 0 p.1) + p.2))) := fun f hf ↦
      hf.comp (hΦ_c.comp (hmk_c.comp
        (continuous_fst.prodMk ((hψ_c.comp continuous_fst).add continuous_snd))))
    have hcont_inner : ∀ (f : R2 → ℝ), Continuous f → ∀ (B : ℝ), (∀ x, ‖f x‖ ≤ B) →
        Continuous fun y₀ : ℝ ↦
          ∫ s in Ioo 0 δ, f (Φ (mkR2 y₀ (C.profile (EuclideanSpace.single 0 y₀) + s))) := by
      intro f hf B hB
      have hj := hjoint_c f hf
      exact continuous_of_dominated
        (fun y₀ ↦ (hj.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun _ ↦ ae_of_all _ fun _ ↦ hB _)
        (integrableOn_const (by simp [Real.volume_Ioo]))
        (ae_of_all _ fun _ ↦ hj.comp (continuous_id.prodMk continuous_const))
    have hshift_eq : ∀ (f : R2 → ℝ) (y₀ : ℝ),
        ∫ s in Ioo (C.profile (EuclideanSpace.single 0 y₀))
            (C.profile (EuclideanSpace.single 0 y₀) + δ), f (Φ (mkR2 y₀ s)) =
          ∫ t in Ioo 0 δ, f (Φ (mkR2 y₀ (C.profile (EuclideanSpace.single 0 y₀) + t))) := by
      intro f y₀
      let ψ₀ := C.profile (EuclideanSpace.single 0 y₀)
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_of_le hδ_pos.le]
      simpa [add_comm] using
        (intervalIntegral.integral_comp_add_left (fun s ↦ f (Φ (mkR2 y₀ s))) ψ₀
          (a := 0) (b := δ)).symm
    have hline_int : ∀ (f : R2 → ℝ), Continuous f → ∀ (y₀ : ℝ),
        IntegrableOn (fun t ↦ f (Φ (mkR2 y₀ (C.profile (EuclideanSpace.single 0 y₀) + t))))
          (Ioo 0 δ) volume := fun f hf y₀ ↦
      ((hjoint_c f hf).comp (continuous_const.prodMk continuous_id)).continuousOn
        |>.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
    rw [hchg2 _ hint1, hchg2 _ hint2, ← integral_const_mul]
    simp_rw [hshift_eq (fun x ↦ |φ n x|), hshift_eq (fun x ↦ ‖fderiv ℝ (φ n : R2 → ℝ) x‖)]
    have hbdd_i1 : IntegrableOn (fun y₀ ↦
        ∫ t in Ioo 0 δ, |φ n (Φ (mkR2 y₀ (C.profile (EuclideanSpace.single 0 y₀) + t)))|)
        (Ioo (-a) a) volume := by
      obtain ⟨B, hB⟩ := (φ n).hasCompactSupport.exists_bound_of_continuous (φ n).continuous
      refine (integrableOn_const (by simp [Real.volume_Ioo] : volume (Ioo (-a) a) ≠ (⊤ : ℝ≥0∞))
        (C := δ * B)).mono'
        ((hcont_inner (fun x ↦ |φ n x|) (φ n).continuous.abs B
          (fun x ↦ by simpa using hB x)).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun y₀ _ ↦ ?_)
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)]
      calc _ ≤ ∫ _ in Ioo 0 δ, B := setIntegral_mono_on
            (hline_int (fun x ↦ |φ n x|) (φ n).continuous.abs y₀)
            (integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo
            (fun _ _ ↦ by simpa using hB _)
        _ = δ * B := by simp [smul_eq_mul, max_eq_left hδ_pos.le]
    have hbdd_i2 : IntegrableOn (fun y₀ ↦
        δ * ∫ s in Ioo 0 δ, ‖fderiv ℝ (φ n : R2 → ℝ) (Φ (mkR2 y₀
          (C.profile (EuclideanSpace.single 0 y₀) + s)))‖) (Ioo (-a) a) volume := by
      obtain ⟨B, hB⟩ := ((φ n).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
        ((φ n).contDiff.continuous_fderiv (by simp))
      refine (integrableOn_const (by simp [Real.volume_Ioo] : volume (Ioo (-a) a) ≠ (⊤ : ℝ≥0∞))
        (C := δ * (δ * B))).mono'
        ((continuous_const.mul (hcont_inner (fun x ↦ ‖fderiv ℝ (φ n : R2 → ℝ) x‖)
          ((φ n).contDiff.continuous_fderiv (by simp)).norm B
          (fun x ↦ by simpa using hB x))).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun y₀ _ ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg hδ_pos.le
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
      calc _ ≤ ∫ _ in Ioo 0 δ, B := setIntegral_mono_on
            (hline_int (fun x ↦ ‖fderiv ℝ (φ n : R2 → ℝ) x‖)
              ((φ n).contDiff.continuous_fderiv (by simp)).norm y₀)
            (integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo
            (fun _ _ ↦ by simpa using hB _)
        _ = δ * B := by simp [smul_eq_mul, max_eq_left hδ_pos.le]
    refine setIntegral_mono_on hbdd_i1 hbdd_i2 measurableSet_Ioo fun y₀ hy₀ ↦ ?_
    let ψ₀ := C.profile (EuclideanSpace.single 0 y₀)
    calc ∫ t in Ioo 0 δ, |φ n (Φ (mkR2 y₀ (ψ₀ + t)))|
        ≤ ∫ _ in Ioo 0 δ, ∫ s in Ioo 0 δ, ‖fderiv ℝ (φ n : R2 → ℝ) (Φ (mkR2 y₀ (ψ₀ + s)))‖ :=
          setIntegral_mono_on
            (hline_int (fun x ↦ |φ n x|) (φ n).continuous.abs y₀)
            (integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo
            (fun t ht ↦ hftc_n n y₀ hy₀ t ht)
      _ = δ * ∫ s in Ioo 0 δ, ‖fderiv ℝ (φ n : R2 → ℝ) (Φ (mkR2 y₀ (ψ₀ + s)))‖ := by
          simp [smul_eq_mul, max_eq_left hδ_pos.le]
  -- Pass `n → ∞`: `∫_{Φ(U)} |p| ≤ δ ∫_{Φ(U)} ‖fderiv p‖`.
  have hlim_ineq : ∫ x in Φ '' U, |p x| ≤ δ * ∫ x in Φ '' U, ‖fderiv ℝ p x‖ := by
    have hfin_ΦU : volume (Φ '' U) < (⊤ : ℝ≥0∞) := hvol_ΦU ▸ ENNReal.ofReal_lt_top
    have hsubΩ : Φ '' U ⊆ (Ω : Set R2) := hΦU_sub.trans inter_subset_left
    have hlhs_tend : Tendsto (fun n ↦ ∫ x in Φ '' U, |φ n x|) atTop
        (𝓝 (∫ x in Φ '' U, |p x|)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hL1_val
      have hi1 : IntegrableOn (fun x ↦ |φ n x|) (Φ '' U) volume :=
        ((φ n).continuous.abs.integrable_of_hasCompactSupport
          ((φ n).hasCompactSupport.comp_left abs_zero)).integrableOn
      have hi2 : IntegrableOn (fun x ↦ |p x|) (Φ '' U) volume := by
        obtain ⟨C', hC'⟩ := (isCompact_closedBall z R).exists_bound_of_continuousOn
          hp.continuous.continuousOn
        exact (integrableOn_const (C := C') hfin_ΦU.ne).mono' hp.continuous.abs.aestronglyMeasurable
          (ae_restrict_of_forall_mem hΦU_meas fun x hx ↦
            by simpa using hC' x (Metric.ball_subset_closedBall (hΦU_sub hx).2))
      rw [Real.norm_eq_abs, ← integral_sub hi1 hi2]
      calc |∫ x in Φ '' U, (|φ n x| - |p x|)|
          ≤ ∫ x in Φ '' U, |(|φ n x| - |p x|)| := abs_integral_le_integral_abs
        _ ≤ ∫ x in Φ '' U, |φ n x - p x| :=
            setIntegral_mono_on (hi1.sub hi2).abs
              (by
                obtain ⟨C', hC'⟩ := (isCompact_closedBall z R).exists_bound_of_continuousOn
                  hp.continuous.continuousOn
                exact (((φ n).continuous.integrable_of_hasCompactSupport
                  (φ n).hasCompactSupport).integrableOn.sub
                  ((integrableOn_const hfin_ΦU.ne).mono' hp.continuous.aestronglyMeasurable
                    (ae_restrict_of_forall_mem hΦU_meas fun x hx ↦
                      hC' x (Metric.ball_subset_closedBall (hΦU_sub hx).2)))).abs)
              hΦU_meas (fun x _ ↦ abs_abs_sub_abs_le_abs_sub _ _)
        _ ≤ ∫ x in (Ω : Set R2), |φ n x - p x| :=
            setIntegral_mono_set (by
              have hi : Integrable (fun x ↦ W1p.value (u_seq n) x - W1p.value q x)
                  (volume.restrict (Ω : Set R2)) :=
                memLp_one_iff_integrable.mp ((Lp.memLp _).sub (Lp.memLp _))
              exact hi.abs.congr (by
                filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 1 (φ n),
                  hae] with x h1 h2
                rw [← hφ n, W1p.value_ofTestFunctionₗ, h1, h2]))
              (ae_of_all _ fun _ ↦ abs_nonneg _) (ae_of_all _ hsubΩ)
    have hrhs_tend : Tendsto (fun n ↦ δ * ∫ x in Φ '' U, ‖fderiv ℝ (φ n : R2 → ℝ) x‖) atTop
        (𝓝 (δ * ∫ x in Φ '' U, ‖fderiv ℝ p x‖)) := by
      refine Tendsto.const_mul δ ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hL1_grad
      have hi1 : IntegrableOn (fun x ↦ ‖fderiv ℝ (φ n : R2 → ℝ) x‖) (Φ '' U) volume :=
        (((φ n).contDiff.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport
          (((φ n).hasCompactSupport.fderiv ℝ).comp_left norm_zero)).integrableOn
      have hi2 : IntegrableOn (fun x ↦ ‖fderiv ℝ p x‖) (Φ '' U) volume :=
        (integrableOn_const (C := G) hfin_ΦU.ne).mono'
          (hp.continuous_fderiv (by simp)).norm.aestronglyMeasurable
          (ae_restrict_of_forall_mem hΦU_meas fun x hx ↦ by
            simpa using hG x (Metric.ball_subset_closedBall
              (Metric.ball_subset_ball (min_le_right _ _) (hΦU_sub hx).2)))
      rw [Real.norm_eq_abs, ← integral_sub hi1 hi2]
      calc |∫ x in Φ '' U, (‖fderiv ℝ (φ n : R2 → ℝ) x‖ - ‖fderiv ℝ p x‖)|
          ≤ ∫ x in Φ '' U, |‖fderiv ℝ (φ n : R2 → ℝ) x‖ - ‖fderiv ℝ p x‖| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in Φ '' U, ‖fderiv ℝ (φ n : R2 → ℝ) x - fderiv ℝ p x‖ :=
            setIntegral_mono_on (hi1.sub hi2).abs
              ((((φ n).contDiff.continuous_fderiv (by simp)).sub
                (hp.continuous_fderiv (by simp))).norm.continuousOn.integrableOn_compact
                (isCompact_closedBall z R) |>.mono_set
                (hΦU_sub.trans (inter_subset_right.trans Metric.ball_subset_closedBall)))
              hΦU_meas (fun x _ ↦ abs_norm_sub_norm_le _ _)
        _ ≤ ∫ x in (Ω : Set R2), ‖fderiv ℝ (φ n : R2 → ℝ) x - fderiv ℝ p x‖ := by
            have hgrad_p : W1p.gradient q =ᵐ[volume.restrict (Ω : Set R2)] gradient p := by
              have hloc_g : LocallyIntegrableOn (fderiv ℝ p) Ω volume :=
                (hp.continuous_fderiv (by simp)).locallyIntegrable.locallyIntegrableOn _
              have hw1 : HasWeakFDerivOn volume Ω p (fderiv ℝ p) :=
                TauCeti.hasWeakFDerivOn_of_differentiableOn hloc_g
                  (fun x _ ↦ hp.differentiable (by simp) x)
              have hw2 : HasWeakFDerivOn volume Ω p (fun x ↦ innerSL ℝ (W1p.gradient q x)) :=
                (W1p.hasWeakFDerivOn q).congr_ae hae
              filter_upwards [hw2.ae_eq hw1] with x hx
              apply ext_inner_right ℝ
              intro v
              simpa [innerSL_apply_apply, gradient, InnerProductSpace.toDual_symm_apply] using
                congrArg (fun L : R2 →L[ℝ] ℝ ↦ L v) hx
            refine setIntegral_mono_set ?_ (ae_of_all _ fun _ ↦ norm_nonneg _)
              (ae_of_all _ hsubΩ)
            have hi : Integrable (fun x ↦ ‖W1p.gradient (u_seq n) x - W1p.gradient q x‖)
                (volume.restrict (Ω : Set R2)) :=
              (memLp_one_iff_integrable.mp ((Lp.memLp _).sub (Lp.memLp _))).norm
            refine hi.congr ?_
            filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 1
              (φ n), hgrad_p] with x h1 h2
            rw [← hφ n, W1p.gradient_ofTestFunctionₗ, h1, h2]
            have : gradient (φ n : R2 → ℝ) x - gradient p x =
                (InnerProductSpace.toDual ℝ R2).symm
                  (fderiv ℝ (φ n : R2 → ℝ) x - fderiv ℝ p x) := by simp [gradient]
            rw [this, LinearIsometryEquiv.norm_map]
    exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hmain_n)
  -- Finally bound `|p z|` using oscillation `< ε / 2` (we have `< ε`) and `G * δ ≤ ε / 2`.
  have hlower : (|p z| - ε / 2) * (2 * a * δ) ≤ ∫ x in Φ '' U, |p x| := by
    have hpt : ∀ x ∈ Φ '' U, |p z| - ε / 2 ≤ |p x| := by
      intro x hx
      have hxb : dist x z < ρ := Metric.mem_ball.mp
        (Metric.ball_subset_ball (min_le_right _ _) (hΦU_sub hx).2)
      have hdp : |p x - p z| < ε / 2 := by simpa [Real.dist_eq] using hρ hxb
      linarith [abs_sub_abs_le_abs_sub (p z) (p x), abs_sub_comm (p z) (p x)]
    calc (|p z| - ε / 2) * (2 * a * δ) = ∫ _ in Φ '' U, (|p z| - ε / 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_ΦU,
            ENNReal.toReal_ofReal (show 0 ≤ 2 * a * δ by positivity), mul_comm]
      _ ≤ ∫ x in Φ '' U, |p x| :=
          setIntegral_mono_on
            (integrableOn_const (by rw [hvol_ΦU]; exact ENNReal.ofReal_ne_top))
            (hp.continuous.abs.continuousOn.integrableOn_compact (isCompact_closedBall z R)
              |>.mono_set (hΦU_sub.trans (inter_subset_right.trans Metric.ball_subset_closedBall)))
            hΦU_meas hpt
  have hupper : δ * ∫ x in Φ '' U, ‖fderiv ℝ p x‖ ≤ (δ * G) * (2 * a * δ) := by
    have hmono : ∫ x in Φ '' U, ‖fderiv ℝ p x‖ ≤ ∫ _ in Φ '' U, G :=
      setIntegral_mono_on
        ((hp.continuous_fderiv (by simp)).norm.continuousOn.integrableOn_compact
          (isCompact_closedBall z R) |>.mono_set
          (hΦU_sub.trans (inter_subset_right.trans Metric.ball_subset_closedBall)))
        (integrableOn_const (by rw [hvol_ΦU]; exact ENNReal.ofReal_ne_top))
        hΦU_meas (fun x hx ↦ hG x (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (min_le_right _ _) (hΦU_sub hx).2)))
    calc δ * ∫ x in Φ '' U, ‖fderiv ℝ p x‖
        ≤ δ * ∫ _ in Φ '' U, G := mul_le_mul_of_nonneg_left hmono hδ_pos.le
      _ = (δ * G) * (2 * a * δ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_ΦU,
            ENNReal.toReal_ofReal (show 0 ≤ 2 * a * δ by positivity)]; ring
  have hpos_vol : 0 < 2 * a * δ := by positivity
  have hcomb : |p z| - ε / 2 ≤ δ * G :=
    le_of_mul_le_mul_right (hlower.trans (hlim_ineq.trans hupper)) hpos_vol
  have hδG : δ * G ≤ ε / 2 := by
    calc δ * G ≤ (ε / (2 * (G + 1))) * G := mul_le_mul_of_nonneg_right (min_le_right _ _) hG_nn
      _ ≤ (ε / (2 * (G + 1))) * (G + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 2 := by field_simp
  linarith

/-! ### 4. Proposition 4.2: Geometry of the Zero-Trace Kernel -/

/-- A bounded nonempty open set in `ℝ²` has at least two distinct frontier points. -/
private lemma exists_two_frontier_points {Ω : Opens R2} (hne : (Ω : Set R2).Nonempty)
    (hb : Bornology.IsBounded (Ω : Set R2)) :
    ∃ z₁ z₂ : R2, z₁ ∈ frontier (Ω : Set R2) ∧ z₂ ∈ frontier (Ω : Set R2) ∧ z₁ ≠ z₂ := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨R, hR⟩ := hb.subset_closedBall p
  have hit : ∀ v : R2, v ≠ 0 → ∃ t : ℝ, 0 < t ∧ p + t • v ∈ frontier (Ω : Set R2) := by
    intro v hv
    let T := {t : ℝ | 0 ≤ t ∧ p + t • v ∈ (Ω : Set R2)}
    have hT_ne : T.Nonempty := ⟨0, le_rfl, by simpa using hp⟩
    have hT_bdd : BddAbove T := by
      refine ⟨(max R 0 + 1) / ‖v‖, fun t ⟨ht0, htm⟩ ↦ ?_⟩
      have hd : ‖t • v‖ ≤ R := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hR htm)
      rw [norm_smul, Real.norm_of_nonneg ht0] at hd
      rw [le_div_iff₀ (norm_pos_iff.mpr hv)]
      linarith [le_max_left R 0]
    let t₀ := sSup T
    have ht0_pos : 0 < t₀ := by
      obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp Ω.isOpen p hp
      let s := δ / (2 * ‖v‖)
      have hs_pos : 0 < s := by positivity
      have hs_mem : s ∈ T := by
        refine ⟨hs_pos.le, hδsub ?_⟩
        simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hs_pos.le, s]
        field_simp
        linarith
      exact hs_pos.trans_le (le_csSup hT_bdd hs_mem)
    refine ⟨t₀, ht0_pos, ?_, ?_⟩
    · rw [_root_.mem_closure_iff]
      intro U hU hmem
      obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hU _ hmem
      obtain ⟨t, htT, hgt⟩ := exists_lt_of_lt_csSup hT_ne
        (sub_lt_self t₀ (div_pos hε (norm_pos_iff.mpr hv)))
      refine ⟨p + t • v, hεsub ?_, htT.2⟩
      simp only [Metric.mem_ball, dist_eq_norm]
      have : (p + t • v) - (p + t₀ • v) = (t - t₀) • v := by module
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (le_csSup hT_bdd htT))]
      have : t₀ - t < ε / ‖v‖ := by linarith
      have : (t₀ - t) * ‖v‖ < ε := (lt_div_iff₀ (norm_pos_iff.mpr hv)).mp this
      linarith
    · intro hint
      have hΩ_mem : p + t₀ • v ∈ (Ω : Set R2) := interior_subset hint
      obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp Ω.isOpen _ hΩ_mem
      let s := t₀ + δ / (2 * ‖v‖)
      have hs_mem : s ∈ T := by
        refine ⟨by linarith [div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hv))], hδsub ?_⟩
        simp only [Metric.mem_ball, dist_eq_norm, s]
        have : (p + (t₀ + δ / (2 * ‖v‖)) • v) - (p + t₀ • v) = (δ / (2 * ‖v‖)) • v := by module
        rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp
        linarith
      linarith [le_csSup hT_bdd hs_mem, div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hv))]
  have he0 : (EuclideanSpace.single 0 (1 : ℝ) : R2) ≠ 0 := by simp
  have hneg : (-(EuclideanSpace.single 0 (1 : ℝ)) : R2) ≠ 0 := neg_ne_zero.mpr he0
  obtain ⟨t₁, ht₁, hz₁⟩ := hit _ he0
  obtain ⟨t₂, ht₂, hz₂⟩ := hit _ hneg
  refine ⟨p + t₁ • EuclideanSpace.single 0 1, p + t₂ • (-(EuclideanSpace.single 0 1)),
    hz₁, hz₂, ?_⟩
  intro heq
  have h0 := congrArg (fun x : R2 ↦ x 0) heq
  simp at h0
  linarith

  -- An affine function on a bounded open set vanishing on `frontier Ω` is identically `0`.
private lemma affine_eq_zero_of_frontier_eq_zero {Ω : Opens R2}
    (hne : (Ω : Set R2).Nonempty)
    (hb : Bornology.IsBounded (Ω : Set R2)) {β γ δ : ℝ}
    (hfr : ∀ z ∈ frontier (Ω : Set R2), quadKernelPoly 0 β γ δ z = 0) :
    β = 0 ∧ γ = 0 ∧ δ = 0 := by
  obtain ⟨p, hp⟩ := hne
  have hit_dir : ∀ v : R2, v ≠ 0 → ∃ t : ℝ, 0 < t ∧ p + t • v ∈ frontier (Ω : Set R2) := by
    intro v hv
    obtain ⟨R, hR⟩ := hb.subset_closedBall p
    let T := {t : ℝ | 0 ≤ t ∧ p + t • v ∈ (Ω : Set R2)}
    have hT_ne : T.Nonempty := ⟨0, le_rfl, by simpa using hp⟩
    have hT_bdd : BddAbove T := by
      refine ⟨(max R 0 + 1) / ‖v‖, fun t ⟨ht0, htm⟩ ↦ ?_⟩
      have hd : ‖t • v‖ ≤ R := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hR htm)
      rw [norm_smul, Real.norm_of_nonneg ht0] at hd
      rw [le_div_iff₀ (norm_pos_iff.mpr hv)]
      linarith [le_max_left R 0]
    let t₀ := sSup T
    have ht0_pos : 0 < t₀ := by
      obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp Ω.isOpen p hp
      let s := ε / (2 * ‖v‖)
      have hs_pos : 0 < s := by positivity
      refine hs_pos.trans_le (le_csSup hT_bdd ⟨hs_pos.le, hεsub ?_⟩)
      simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs_pos.le, s]
      field_simp; linarith
    refine ⟨t₀, ht0_pos, ?_, ?_⟩
    · rw [_root_.mem_closure_iff]
      intro U hU hmem
      obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hU _ hmem
      obtain ⟨t, htT, hgt⟩ := exists_lt_of_lt_csSup hT_ne
        (sub_lt_self t₀ (div_pos hε (norm_pos_iff.mpr hv)))
      refine ⟨p + t • v, hεsub ?_, htT.2⟩
      simp only [Metric.mem_ball, dist_eq_norm]
      have : (p + t • v) - (p + t₀ • v) = (t - t₀) • v := by module
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (le_csSup hT_bdd htT))]
      have : t₀ - t < ε / ‖v‖ := by linarith
      have : (t₀ - t) * ‖v‖ < ε := (lt_div_iff₀ (norm_pos_iff.mpr hv)).mp this
      linarith
    · intro hint
      obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp Ω.isOpen _ (interior_subset hint)
      let s := t₀ + ε / (2 * ‖v‖)
      have hs_mem : s ∈ T := by
        refine ⟨by positivity, hεsub ?_⟩
        simp only [Metric.mem_ball, dist_eq_norm, s]
        have : (p + (t₀ + ε / (2 * ‖v‖)) • v) - (p + t₀ • v) = (ε / (2 * ‖v‖)) • v := by module
        rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp; linarith
      linarith [le_csSup hT_bdd hs_mem, div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hv))]
  have hline : ∀ v : R2, v ≠ 0 → β * v 0 + γ * v 1 = 0 := by
    intro v hv
    obtain ⟨t₁, ht₁, hz₁⟩ := hit_dir v hv
    obtain ⟨t₂, ht₂, hz₂⟩ := hit_dir (-v) (neg_ne_zero.mpr hv)
    have h1 := hfr _ hz₁
    have h2 := hfr _ hz₂
    simp only [quadKernelPoly, zero_div, zero_mul, zero_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.neg_apply, smul_eq_mul] at h1 h2
    have hdiff : (t₁ + t₂) * (β * v 0 + γ * v 1) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (by linarith)
  have hβ : β = 0 := by simpa using hline (EuclideanSpace.single 0 1) (by simp)
  have hγ : γ = 0 := by simpa using hline (EuclideanSpace.single 1 1) (by simp)
  obtain ⟨z₁, _, hz₁, _, _⟩ := exists_two_frontier_points ⟨p, hp⟩ hb
  have hδ : δ = 0 := by
    have := hfr z₁ hz₁
    simpa [quadKernelPoly, hβ, hγ] using this
  exact ⟨hβ, hγ, hδ⟩

/-- **Proposition 4.2 (`prop:dense_kernel_geometry`)**: on a bounded connected Lipschitz domain
`Ω ⊂ ℝ²` (nonempty), `𝒦₀ = {0}` unless `Ω` is an open disk `ball x₀ R` (`R > 0`), in which case
`𝒦₀ = span {q₀}` with `q₀ = diskKernelGen x₀ R`. -/
theorem proposition_4_2_kernel_geometry {Ω : Opens R2} (hne : (Ω : Set R2).Nonempty)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set R2)) (hconn : IsConnected (Ω : Set R2)) :
    ((¬ ∃ (x₀ : R2) (R : ℝ), 0 < R ∧ (Ω : Set R2) = Metric.ball x₀ R) →
      zeroTraceKernel Ω = ⊥) ∧
    (∀ (x₀ : R2) (R : ℝ), 0 < R → (Ω : Set R2) = Metric.ball x₀ R →
      ∃ q₀ : W1p volume Ω 1,
        W1p.value q₀ =ᵐ[volume.restrict (Ω : Set R2)] diskKernelGen x₀ R ∧
        zeroTraceKernel Ω = Submodule.span ℝ {q₀}) := by
  have hb : Bornology.IsBounded (Ω : Set R2) := (isBoundedLipschitzDomain_iff.mp hΩ).1
  -- Every `q ∈ zeroTraceKernel Ω` agrees a.e. with a `quadKernelPoly` vanishing on `frontier Ω`.
  have hchar : ∀ q ∈ zeroTraceKernel Ω,
      ∃ α β γ δ : ℝ,
        W1p.value q =ᵐ[volume.restrict (Ω : Set R2)] quadKernelPoly α β γ δ ∧
        ∀ z ∈ frontier (Ω : Set R2), quadKernelPoly α β γ δ z = 0 := by
    intro q hq
    have hloc : LocallyIntegrableOn (W1p.value q) (Ω : Set R2) volume :=
      IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.mp (Lp.memLp (W1p.value q)))
    have hq_mem : q ∈ w1p0Submodule volume Ω 1 ∧ HasDistTD2Measure Ω q 0 :=
      mem_zeroTraceKernel_iff.mp hq
    have h0 : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set R2), W1p.value q x * td2Test0 Ω φ x = 0 := by
      intro φ
      have hcoord0 : coordSignedMeasure (0 : VectorMeasure Ω R2) 0 = 0 := by
        ext s _; simp [coordSignedMeasure_apply]
      have h := hq_mem.2.2.1 φ
      rw [hcoord0] at h
      simpa using h
    have h1 : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set R2), W1p.value q x * td2Test1 Ω φ x = 0 := by
      intro φ
      have hcoord1 : coordSignedMeasure (0 : VectorMeasure Ω R2) 1 = 0 := by
        ext s _; simp [coordSignedMeasure_apply]
      have h := hq_mem.2.2.2 φ
      rw [hcoord1] at h
      simpa using h
    obtain ⟨α, β, γ, δ, hae⟩ := lemma_4_1_distributional_kernel hconn hloc h0 h1
    have hfr := frontier_eq_zero_of_mem_w1p0_continuous hΩ hq_mem.1
      ((contDiff_quadKernelPoly α β γ δ).of_le (by simp)) hae
    exact ⟨α, β, γ, δ, hae, hfr⟩
  -- Helper: any nonzero `q ∈ zeroTraceKernel Ω` forces `Ω = ball x₀ R` and `q = α q₀`.
  have hdisk : ∀ q ∈ zeroTraceKernel Ω, q ≠ 0 →
      ∃ (x₀ : R2) (R : ℝ) (α : ℝ), 0 < R ∧ α ≠ 0 ∧
        (Ω : Set R2) = Metric.ball x₀ R ∧
        W1p.value q =ᵐ[volume.restrict (Ω : Set R2)] fun x ↦ α * diskKernelGen x₀ R x := by
    intro q hq hne_q
    obtain ⟨α, β, γ, δ, hae, hfr⟩ := hchar q hq
    have hα_ne : α ≠ 0 := by
      intro hα0
      subst hα0
      obtain ⟨hβ, hγ, hδ⟩ := affine_eq_zero_of_frontier_eq_zero hne hb hfr
      apply hne_q
      have hval0 : W1p.value q = 0 := by
        apply Lp.ext
        filter_upwards [hae, Lp.coeFn_zero ℝ 1 (volume.restrict (Ω : Set R2))] with x hx hz
        rw [hx, hz]; simp [quadKernelPoly, hβ, hγ, hδ]
      have hgrad0 : W1p.gradient q = 0 := by
        have hw1 : HasWeakFDerivOn volume Ω (fun _ ↦ (0 : ℝ)) (fun _ ↦ 0) :=
          hasWeakFDerivOn_zero
        have hw2 : HasWeakFDerivOn volume Ω (fun _ ↦ (0 : ℝ))
            (fun x ↦ innerSL ℝ (W1p.gradient q x)) :=
          (W1p.hasWeakFDerivOn q).congr_ae (by
            rw [hval0]; exact Lp.coeFn_zero ℝ 1 _)
        apply Lp.ext
        filter_upwards [hw2.ae_eq hw1, Lp.coeFn_zero R2 1 (volume.restrict (Ω : Set R2))]
          with x hx hz
        rw [hz]
        apply ext_inner_right ℝ
        intro v
        have := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L v) hx
        simpa [innerSL_apply_apply] using this
      exact W1p.ext (hval0.trans (W1p.value_zero).symm) (hgrad0.trans (W1p.gradient_zero).symm)
    let x₀ : R2 := mkR2 (-(β / α)) (-(γ / α))
    let c : ℝ := (2 * δ) / α - (β / α) ^ 2 - (γ / α) ^ 2
    have hcomp : ∀ x : R2,
        quadKernelPoly α β γ δ x =
          (α / 2) * ((x 0 - x₀ 0) ^ 2 + (x 1 - x₀ 1) ^ 2 + c) := by
      intro x
      unfold quadKernelPoly
      simp only [x₀, mkR2_apply_zero, mkR2_apply_one, c]
      field_simp; ring
    obtain ⟨z₁, z₂, hz₁, hz₂, hneq⟩ := exists_two_frontier_points hne hb
    have hsq1 : (z₁ 0 - x₀ 0) ^ 2 + (z₁ 1 - x₀ 1) ^ 2 + c = 0 := by
      have := hfr z₁ hz₁; rw [hcomp] at this
      exact (mul_eq_zero.mp this).resolve_left (div_ne_zero hα_ne two_ne_zero)
    have hR_pos : 0 < -c := by
      have hc_le : 0 ≤ -c := by linarith [sq_nonneg (z₁ 0 - x₀ 0), sq_nonneg (z₁ 1 - x₀ 1)]
      by_contra h
      have hc0 : c = 0 := by linarith
      have hsq2 : (z₂ 0 - x₀ 0) ^ 2 + (z₂ 1 - x₀ 1) ^ 2 + c = 0 := by
        have := hfr z₂ hz₂; rw [hcomp] at this
        exact (mul_eq_zero.mp this).resolve_left (div_ne_zero hα_ne two_ne_zero)
      have hz1_eq : z₁ = x₀ := by
        ext i; fin_cases i
        · simp; nlinarith [sq_nonneg (z₁ 1 - x₀ 1)]
        · simp; nlinarith [sq_nonneg (z₁ 0 - x₀ 0)]
      have hz2_eq : z₂ = x₀ := by
        ext i; fin_cases i
        · simp; nlinarith [sq_nonneg (z₂ 1 - x₀ 1)]
        · simp; nlinarith [sq_nonneg (z₂ 0 - x₀ 0)]
      exact hneq (hz1_eq.trans hz2_eq.symm)
    let R := Real.sqrt (-c)
    have hR : 0 < R := Real.sqrt_pos.mpr hR_pos
    have hR2 : R ^ 2 = -c := Real.sq_sqrt hR_pos.le
    have hq_eq : ∀ x : R2, quadKernelPoly α β γ δ x = α * diskKernelGen x₀ R x := by
      intro x; rw [hcomp x]; unfold diskKernelGen; rw [hR2]; ring
    have hfr_sub : frontier (Ω : Set R2) ⊆ Metric.sphere x₀ R := by
      intro z hz
      have := hfr z hz
      rw [hq_eq] at this
      have h0 := (mul_eq_zero.mp this).resolve_left hα_ne
      unfold diskKernelGen at h0
      rw [Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg hR.le, dist_eq_norm,
        EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      linarith
    have hΩ_sub : (Ω : Set R2) ⊆ Metric.ball x₀ R := by
      intro p hp
      have hcomp_cl : IsCompact (closure (Ω : Set R2)) := hb.isCompact_closure
      obtain ⟨x_max, hx_max_cl, hx_max⟩ := hcomp_cl.exists_isMaxOn
        (hne.mono subset_closure) (contDiff_diskKernelGen x₀ R).continuous.continuousOn
      have hx_max_fr : x_max ∈ frontier (Ω : Set R2) := by
        by_contra hnot
        have hx_int : x_max ∈ (Ω : Set R2) := by
          have : x_max ∈ interior (Ω : Set R2) :=
            by_contra fun hi ↦ hnot ⟨hx_max_cl, hi⟩
          exact interior_subset this
        have hloc_max : IsLocalMax (diskKernelGen x₀ R) x_max :=
          Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx_int) fun y hy ↦
            hx_max (subset_closure hy)
        have hf1 : (fun t : ℝ ↦ diskKernelGen x₀ R (mkR2 (x_max 0 + t) (x_max 1))) =
            fun t : ℝ ↦ diskKernelGen x₀ R x_max + (x_max 0 - x₀ 0) * t + t ^ 2 / 2 := by
          funext t; unfold diskKernelGen; simp; ring
        have hcont : Continuous (fun t : ℝ ↦ mkR2 (x_max 0 + t) (x_max 1)) := by
          have hlin : (fun t : ℝ ↦ mkR2 (x_max 0 + t) (x_max 1)) =
              fun t : ℝ ↦ x_max + t • EuclideanSpace.single 0 (1 : ℝ) := by
            funext t; ext i; fin_cases i <;> simp
          rw [hlin]; exact continuous_const.add (continuous_id.smul continuous_const)
        have h0_eq : mkR2 (x_max 0 + 0) (x_max 1) = x_max := by ext i; fin_cases i <;> simp
        have hev : ∀ᶠ t : ℝ in 𝓝 0,
            (x_max 0 - x₀ 0) * t + t ^ 2 / 2 ≤ 0 := by
          filter_upwards [hcont.continuousAt.eventually (h0_eq ▸ hloc_max)] with t ht
          have hval : diskKernelGen x₀ R (mkR2 (x_max 0 + t) (x_max 1)) =
              diskKernelGen x₀ R x_max + (x_max 0 - x₀ 0) * t + t ^ 2 / 2 :=
            congrFun hf1 t
          have ht' : diskKernelGen x₀ R (mkR2 (x_max 0 + t) (x_max 1)) ≤
              diskKernelGen x₀ R x_max := by
            change diskKernelGen x₀ R (mkR2 (x_max 0 + t) (x_max 1)) ≤
              diskKernelGen x₀ R (mkR2 (x_max 0 + 0) (x_max 1)) at ht
            rwa [h0_eq] at ht
          linarith
        obtain ⟨ε, hε, hε_le⟩ := Metric.eventually_nhds_iff.mp hev
        have hpos := hε_le (show dist (ε / 2) 0 < ε by simp [abs_of_pos hε]; linarith)
        have hneg := hε_le (show dist (-(ε / 2)) 0 < ε by simp [abs_of_pos hε]; linarith)
        nlinarith
      have hmax_zero : diskKernelGen x₀ R x_max = 0 := by
        have := hfr x_max hx_max_fr
        rw [hq_eq] at this
        exact (mul_eq_zero.mp this).resolve_left hα_ne
      have hp_lt : diskKernelGen x₀ R p < 0 := by
        have hp_le : diskKernelGen x₀ R p ≤ 0 := (hx_max (subset_closure hp)).trans_eq hmax_zero
        refine lt_of_le_of_ne hp_le fun hp0 ↦ ?_
        have hloc_max : IsLocalMax (diskKernelGen x₀ R) p :=
          Filter.eventually_of_mem (Ω.isOpen.mem_nhds hp) fun y hy ↦
            (hx_max (subset_closure hy)).trans_eq (hmax_zero.trans hp0.symm)
        have hcont : Continuous (fun t : ℝ ↦ mkR2 (p 0 + t) (p 1)) := by
          have hlin : (fun t : ℝ ↦ mkR2 (p 0 + t) (p 1)) =
              fun t : ℝ ↦ p + t • EuclideanSpace.single 0 (1 : ℝ) := by
            funext t; ext i; fin_cases i <;> simp
          rw [hlin]; exact continuous_const.add (continuous_id.smul continuous_const)
        have h0_eq : mkR2 (p 0 + 0) (p 1) = p := by ext i; fin_cases i <;> simp
        have hev : ∀ᶠ t : ℝ in 𝓝 0, (p 0 - x₀ 0) * t + t ^ 2 / 2 ≤ 0 := by
          filter_upwards [hcont.continuousAt.eventually (h0_eq ▸ hloc_max)] with t ht
          have hval : diskKernelGen x₀ R (mkR2 (p 0 + t) (p 1)) =
              diskKernelGen x₀ R p + (p 0 - x₀ 0) * t + t ^ 2 / 2 := by
            unfold diskKernelGen; simp; ring
          have ht' : diskKernelGen x₀ R (mkR2 (p 0 + t) (p 1)) ≤ diskKernelGen x₀ R p := by
            change diskKernelGen x₀ R (mkR2 (p 0 + t) (p 1)) ≤
              diskKernelGen x₀ R (mkR2 (p 0 + 0) (p 1)) at ht
            rwa [h0_eq] at ht
          linarith
        obtain ⟨ε, hε, hε_le⟩ := Metric.eventually_nhds_iff.mp hev
        have hpos := hε_le (show dist (ε / 2) 0 < ε by simp [abs_of_pos hε]; linarith)
        have hneg := hε_le (show dist (-(ε / 2)) 0 < ε by simp [abs_of_pos hε]; linarith)
        nlinarith
      rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg hR.le, dist_eq_norm,
        EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      unfold diskKernelGen at hp_lt
      linarith
    have hball_sub : Metric.ball x₀ R ⊆ (Ω : Set R2) := by
      obtain ⟨p, hp⟩ := hne
      intro w hw
      by_contra hw_not
      let γ : ℝ → R2 := fun t ↦ (1 - t) • p + t • w
      have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball x₀ R := fun t ht ↦
        (convex_ball x₀ R) (hΩ_sub hp) hw (sub_nonneg.mpr ht.2) ht.1 (by ring)
      let T := {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ γ t ∈ (Ω : Set R2)}
      have hT_ne : T.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [γ] using hp⟩
      have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
      let t₀ := sSup T
      have ht0_icc : t₀ ∈ Icc (0 : ℝ) 1 :=
        ⟨le_csSup hT_bdd ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hp⟩,
          csSup_le hT_ne fun _ ht ↦ ht.1.2⟩
      have hfr_pt : γ t₀ ∈ frontier (Ω : Set R2) := by
        constructor
        · rw [_root_.mem_closure_iff]
          intro U hU hmem
          have hcont : Continuous γ := by fun_prop
          obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp (hU.preimage hcont) t₀ hmem
          obtain ⟨t, htT, hgt⟩ := exists_lt_of_lt_csSup hT_ne (sub_lt_self t₀ hδ)
          exact ⟨γ t, hδsub (by
            simp only [Metric.mem_ball, Real.dist_eq]
            rw [abs_of_nonpos (sub_nonpos.mpr (le_csSup hT_bdd htT))]; linarith),
            htT.2⟩
        · intro hint
          have hmemΩ : γ t₀ ∈ (Ω : Set R2) := interior_subset hint
          have ht0_lt : t₀ < 1 := lt_of_le_of_ne ht0_icc.2 fun h1 ↦
            hw_not (by simpa [γ, h1] using hmemΩ)
          have hcont : Continuous γ := by fun_prop
          obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp (Ω.isOpen.preimage hcont) t₀ hmemΩ
          let s := min 1 (t₀ + δ / 2)
          have hs_gt : t₀ < s := lt_min ht0_lt (by linarith)
          have hs_mem : s ∈ T :=
            ⟨⟨by linarith [ht0_icc.1], min_le_left _ _⟩, hδsub (by
              simp only [Metric.mem_ball, Real.dist_eq]
              rw [abs_of_pos (sub_pos.mpr hs_gt)]
              linarith [min_le_right 1 (t₀ + δ / 2)])⟩
          linarith [le_csSup hT_bdd hs_mem]
      have hsph : γ t₀ ∈ Metric.sphere x₀ R := hfr_sub hfr_pt
      have hbl : γ t₀ ∈ Metric.ball x₀ R := hγ_ball t₀ ht0_icc
      exact (ne_of_lt (Metric.mem_ball.mp hbl)) (Metric.mem_sphere.mp hsph)
    exact ⟨x₀, R, α, hR, hα_ne, subset_antisymm hΩ_sub hball_sub,
      hae.mono fun x hx ↦ hx.trans (hq_eq x)⟩
  constructor
  · intro hnot_disk
    rw [Submodule.eq_bot_iff]
    intro q hq
    by_contra hne_q
    obtain ⟨x₀, R, _, hR, _, heq, _⟩ := hdisk q hq hne_q
    exact hnot_disk ⟨x₀, R, hR, heq⟩
  · intro x₀ R hR hball
    -- Construct `q₀ ∈ W^{1,1}(Ω)` representing `diskKernelGen x₀ R`.
    have hfin : IsFiniteMeasure (volume.restrict (Ω : Set R2)) :=
      ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
    have hmem_v : MemLp (diskKernelGen x₀ R) 1 (volume.restrict (Ω : Set R2)) := by
      obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
        (contDiff_diskKernelGen x₀ R).continuous.continuousOn
      exact MemLp.of_bound (contDiff_diskKernelGen x₀ R).continuous.aestronglyMeasurable C
        (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦
          hC x (Metric.ball_subset_closedBall (hball ▸ hx)))
    have hgrad_eq : ∀ x : R2, gradient (diskKernelGen x₀ R) x = x - x₀ := by
      intro x
      have hfd_disk : ∀ x : R2, HasFDerivAt (diskKernelGen x₀ R) (innerSL ℝ (x - x₀)) x := by
        intro x
        have heq : diskKernelGen x₀ R =
            quadKernelPoly 1 (-(x₀ 0)) (-(x₀ 1)) ((x₀ 0 ^ 2 + x₀ 1 ^ 2 - R ^ 2) / 2) := by
          funext y; unfold diskKernelGen quadKernelPoly; ring
        rw [heq]
        have hq := hasFDerivAt_quadKernelPoly 1 (-(x₀ 0)) (-(x₀ 1))
          ((x₀ 0 ^ 2 + x₀ 1 ^ 2 - R ^ 2) / 2) x
        convert hq using 2
        ext i; fin_cases i <;> simp [sub_eq_add_neg]
      have hfd : HasFDerivAt (diskKernelGen x₀ R) (innerSL ℝ (x - x₀)) x := hfd_disk x
      apply ext_inner_right ℝ
      intro v
      rw [gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv, innerSL_apply_apply]
    have hmem_g : MemLp (gradient (diskKernelGen x₀ R)) 1 (volume.restrict (Ω : Set R2)) :=
      MemLp.of_bound (by
        have heq_g : gradient (diskKernelGen x₀ R) = fun x : R2 ↦ x - x₀ := funext hgrad_eq
        rw [heq_g]
        exact (continuous_id.sub continuous_const).aestronglyMeasurable) R
        (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ by
          rw [hgrad_eq x, ← dist_eq_norm]
          exact (Metric.mem_ball.mp (hball ▸ hx)).le)
    have hweak : HasWeakFDerivOn volume Ω (diskKernelGen x₀ R)
        (fun x ↦ innerSL ℝ (gradient (diskKernelGen x₀ R) x)) := by
      have hfderiv_eq : ∀ x : R2,
          fderiv ℝ (diskKernelGen x₀ R) x = innerSL ℝ (gradient (diskKernelGen x₀ R) x) := by
        intro x; ext v
        rw [gradient, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
      have hloc_g : LocallyIntegrableOn (fderiv ℝ (diskKernelGen x₀ R)) Ω volume := by
        have hc : Continuous (fderiv ℝ (diskKernelGen x₀ R)) :=
          (contDiff_diskKernelGen x₀ R).continuous_fderiv (by simp)
        exact hc.locallyIntegrable.locallyIntegrableOn _
      exact (TauCeti.hasWeakFDerivOn_of_differentiableOn hloc_g
        (fun x _ ↦ (contDiff_diskKernelGen x₀ R).differentiable (by simp) x)).congr_ae_deriv
          (ae_of_all _ hfderiv_eq)
    let q₀ : W1p volume Ω 1 :=
      W1p.mk (hmem_v.toLp _) (hmem_g.toLp _)
        ((hweak.congr_ae hmem_v.coeFn_toLp.symm).congr_ae_deriv
          (hmem_g.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx]))
    have hq0_val : W1p.value q₀ =ᵐ[volume.restrict (Ω : Set R2)] diskKernelGen x₀ R := by
      rw [W1p.value_mk]; exact hmem_v.coeFn_toLp
    have hq0_grad : W1p.gradient q₀ =ᵐ[volume.restrict (Ω : Set R2)]
        gradient (diskKernelGen x₀ R) := by
      rw [W1p.gradient_mk]; exact hmem_g.coeFn_toLp
    have hq0_w110 : q₀ ∈ w1p0Submodule volume Ω 1 :=
      TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp) hb
        (contDiff_diskKernelGen x₀ R).continuous.continuousOn
        (fun z hz ↦ by
          rw [hball, frontier_ball x₀ hR.ne'] at hz
          have hd : (z 0 - x₀ 0) ^ 2 + (z 1 - x₀ 1) ^ 2 = R ^ 2 := by
            have := congrArg (· ^ 2) (Metric.mem_sphere.mp hz)
            rw [dist_eq_norm, EuclideanSpace.norm_sq_eq] at this
            simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using this
          unfold diskKernelGen; linarith)
        hq0_val
    have hq0_mem : q₀ ∈ zeroTraceKernel Ω := by
      have hbv0 : VectorMeasure.HasBoundedVariation (0 : VectorMeasure Ω R2) := by
        rw [VectorMeasure.hasBoundedVariation_iff, VectorMeasure.variation_zero]; simp
      have hcoord0 : ∀ i : Fin 2, coordSignedMeasure (0 : VectorMeasure Ω R2) i = 0 := by
        intro i; ext s _; simp [coordSignedMeasure_apply]
      rw [mem_zeroTraceKernel_iff]
      refine ⟨hq0_w110, hbv0, ?_, ?_⟩
      · intro φ
        have heq : diskKernelGen x₀ R =
            quadKernelPoly 1 (-(x₀ 0)) (-(x₀ 1)) ((x₀ 0 ^ 2 + x₀ 1 ^ 2 - R ^ 2) / 2) := by
          funext y; unfold diskKernelGen quadKernelPoly; ring
        rw [show ∫ x in (Ω : Set R2), W1p.value q₀ x * td2Test0 Ω φ x =
            ∫ x in (Ω : Set R2), quadKernelPoly 1 (-(x₀ 0)) (-(x₀ 1))
              ((x₀ 0 ^ 2 + x₀ 1 ^ 2 - R ^ 2) / 2) x * td2Test0 Ω φ x from
          integral_congr_ae (hq0_val.mono fun x hx ↦ by dsimp only; rw [hx, heq])]
        rw [(dist_td2_eq_zero_of_quadKernelPoly Ω _ _ _ _).1 φ, hcoord0 0]
        change _ = ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; 0]; simp
      · intro φ
        have heq : diskKernelGen x₀ R =
            quadKernelPoly 1 (-(x₀ 0)) (-(x₀ 1)) ((x₀ 0 ^ 2 + x₀ 1 ^ 2 - R ^ 2) / 2) := by
          funext y; unfold diskKernelGen quadKernelPoly; ring
        rw [show ∫ x in (Ω : Set R2), W1p.value q₀ x * td2Test1 Ω φ x =
            ∫ x in (Ω : Set R2), quadKernelPoly 1 (-(x₀ 0)) (-(x₀ 1))
              ((x₀ 0 ^ 2 + x₀ 1 ^ 2 - R ^ 2) / 2) x * td2Test1 Ω φ x from
          integral_congr_ae (hq0_val.mono fun x hx ↦ by dsimp only; rw [hx, heq])]
        rw [(dist_td2_eq_zero_of_quadKernelPoly Ω _ _ _ _).2 φ, hcoord0 1]
        change _ = ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; 0]; simp
    refine ⟨q₀, hq0_val, le_antisymm ?_ (by
      rw [Submodule.span_le, Set.singleton_subset_iff]; exact hq0_mem)⟩
    intro q hq
    rw [Submodule.mem_span_singleton]
    by_cases hne_q : q = 0
    · exact ⟨0, by simp [hne_q]⟩
    · obtain ⟨x₁, R₁, α, hR₁, _, hball₁, hae_q⟩ := hdisk q hq hne_q
      have hsame_ball : Metric.ball x₀ R = Metric.ball x₁ R₁ := hball.symm.trans hball₁
      have hle_ball : ∀ (a b : R2) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
          Metric.ball a r₁ ⊆ Metric.ball b r₂ → ‖a - b‖ + r₁ ≤ r₂ := by
        intro a b r₁ r₂ hr₁ _ hsub
        by_contra hlt
        push Not at hlt
        let u : R2 := if h : a = b then EuclideanSpace.single 0 1 else ‖a - b‖⁻¹ • (a - b)
        have hu_norm : ‖u‖ = 1 := by
          by_cases h : a = b
          · simp [u, h]
          · have hd : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
            simp [u, h, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
              inv_mul_cancel₀ hd.ne']
        have hab_u : a - b = ‖a - b‖ • u := by
          by_cases h : a = b
          · simp [h]
          · have hd : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
            simp [u, h, smul_smul, mul_inv_cancel₀ hd.ne']
        let ε : ℝ := min (r₁ / 2) ((‖a - b‖ + r₁ - r₂) / 2)
        have hε_pos : 0 < ε := lt_min (half_pos hr₁) (by linarith)
        have hε_le1 : ε ≤ r₁ / 2 := min_le_left _ _
        have hε_le2 : ε ≤ (‖a - b‖ + r₁ - r₂) / 2 := min_le_right _ _
        let y : R2 := a + (r₁ - ε) • u
        have hy1 : y ∈ Metric.ball a r₁ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
            Real.norm_of_nonneg (by linarith)]
          linarith
        have hy2 : y ∈ Metric.ball b r₂ := hsub hy1
        rw [Metric.mem_ball, dist_eq_norm] at hy2
        have hdiff : y - b = (‖a - b‖ + (r₁ - ε)) • u := by
          rw [add_smul, ← hab_u]; simp only [y]; abel
        have hnn_sum : 0 ≤ ‖a - b‖ + (r₁ - ε) := by linarith [norm_nonneg (a - b)]
        rw [hdiff, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hnn_sum] at hy2
        linarith
      have h01 := hle_ball x₀ x₁ R R₁ hR hR₁ hsame_ball.subset
      have h10 := hle_ball x₁ x₀ R₁ R hR₁ hR hsame_ball.symm.subset
      have hR_eq : R₁ = R := by linarith [norm_nonneg (x₀ - x₁), norm_nonneg (x₁ - x₀)]
      have hx_eq : x₁ = x₀ := by
        have h0 : ‖x₀ - x₁‖ = 0 := by linarith [norm_nonneg (x₀ - x₁)]
        exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
      subst hx_eq; subst hR_eq
      refine ⟨α, ?_⟩
      have hval_eq : W1p.value (α • q₀) = W1p.value q := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_smul α (W1p.value q₀), hq0_val, hae_q] with x hs h0' hq'
        rw [W1p.value_smul, hs, Pi.smul_apply, smul_eq_mul, h0', hq']
      have hgrad_eq' : W1p.gradient (α • q₀) = W1p.gradient q := by
        have hw1 : HasWeakFDerivOn volume Ω (W1p.value q)
            (fun x ↦ innerSL ℝ (W1p.gradient (α • q₀) x)) :=
          (W1p.hasWeakFDerivOn (α • q₀)).congr_ae (by rw [hval_eq])
        have hw2 : HasWeakFDerivOn volume Ω (W1p.value q)
            (fun x ↦ innerSL ℝ (W1p.gradient q x)) :=
          W1p.hasWeakFDerivOn q
        apply Lp.ext
        filter_upwards [hw1.ae_eq hw2] with x hx
        apply ext_inner_right ℝ
        intro v
        have := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L v) hx
        simpa [innerSL_apply_apply] using this
      exact W1p.ext hval_eq hgrad_eq'

end Papers.arxiv_2611_07837
