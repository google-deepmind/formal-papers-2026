/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rita Ferreira, Diogo A. Gomes, Bashayer H. Majrashi (source paper);
Formal Papers contributors (Lean 4 formalization)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rita Ferreira, Diogo A. Gomes, Bashayer H.
   Majrashi, "Weak-Strong Uniqueness for Second-Order Mean-Field Games", arXiv:2604.00681 (v2),
   https://arxiv.org/abs/2604.00681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00681.EvolutionaryMollifierConvergence
import Papers.arxiv_2604_00681.EvolutionaryRegularity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Spatial Weak Gradient of Backward Temporal Mollification (`cylVRho`)

This module establishes `hasCylinderWeakGrad_cylVRho` and `cylWeakGrad_cylVRho_ae_eq`
for the backward double temporal mollification `cylVRho` used in Section 4.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_00681

open MeasureTheory Filter PaperLib.Analysis.PDE Topology
open scoped Topology

/-! ### 3. Spatial Weak Gradient of `cylVRho` -/

section WeakGradCylVRho

private lemma test_uniform_C1_bounds {d : ℕ} {T : ℝ} {φ : Euc d × ℝ → ℝ}
    (hφ : IsCylinderCompactTest T φ) :
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      (∀ x : Euc d, ∀ r : ℝ, |φ (x, r)| ≤ M₀) ∧
      (∀ x : Euc d, ∀ r : ℝ, ‖fderiv ℝ (fun y ↦ φ (y, r)) x‖ ≤ M₁) ∧
      Continuous (fun q : Euc d × ℝ ↦ fderiv ℝ (fun y ↦ φ (y, q.2)) q.1) ∧
      (∀ x : Euc d, ∀ r : ℝ, r ∉ Set.Ioo 0 T → φ (x, r) = 0) := by
  obtain ⟨hcd, ε, hε, hzero⟩ := hφ
  obtain ⟨M₀, hM₀, hbd₀⟩ := hcd.bounded_on_Icc
  let Dφ : Euc d × ℝ → (Euc d →L[ℝ] ℝ) := fun q ↦
    (fderiv ℝ φ q).comp (ContinuousLinearMap.inl ℝ (Euc d) ℝ)
  have hDφ_eq : ∀ x r, fderiv ℝ (fun y ↦ φ (y, r)) x = Dφ (x, r) := fun x r ↦ by
    have h1 := (hcd.1.differentiable (by simp) (x, r)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Euc d ↦ (y, r))
        (ContinuousLinearMap.inl ℝ (Euc d) ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const r x)
    exact (h1.comp x h2).fderiv
  have hDφ_cont : Continuous Dφ :=
    ((hcd.1.fderiv_right (m := 1) (by norm_num)).continuous).clm_comp continuous_const
  have hDφ_per : IsCylinderContDiff T 0 Dφ := by
    refine ⟨contDiff_zero.mpr hDφ_cont, fun x r k ↦ ?_⟩
    rw [← hDφ_eq, ← hDφ_eq]
    have hshift : (fun y : Euc d ↦ φ (y, r)) = fun y ↦ φ (y + intVec k, r) := by
      funext y; exact (hcd.2 y r k).symm
    have hd : HasFDerivAt (fun y : Euc d ↦ φ (y, r))
        ((fderiv ℝ φ (x + intVec k, r)).comp
          ((ContinuousLinearMap.id ℝ (Euc d)).prod 0)) (x + intVec k) :=
      (hcd.1.differentiable (by simp) (x + intVec k, r)).hasFDerivAt.comp (x + intVec k)
        ((hasFDerivAt_id (x + intVec k)).prodMk (hasFDerivAt_const r (x + intVec k)))
    have hd' : HasFDerivAt (fun y : Euc d ↦ φ (y + intVec k, r))
        ((fderiv ℝ φ (x + intVec k, r)).comp
          ((ContinuousLinearMap.id ℝ (Euc d)).prod 0)) x :=
      (hcd.1.differentiable (by simp) (x + intVec k, r)).hasFDerivAt.comp x
        (((hasFDerivAt_id x).add_const (intVec k)).prodMk (hasFDerivAt_const r x))
    have hcomp : fderiv ℝ (fun y ↦ φ (y + intVec k, r)) x =
        fderiv ℝ (fun y ↦ φ (y, r)) (x + intVec k) := by
      rw [hd'.fderiv, hd.fderiv]
    rw [← hcomp]
    congr 1; exact hshift.symm
  obtain ⟨M₁, hM₁, hbd₁⟩ := hDφ_per.bounded_on_Icc
  have hout : ∀ x : Euc d, ∀ r : ℝ, r ∉ Set.Ioo 0 T → φ (x, r) = 0 := fun x r hr ↦ by
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hr
    exact hzero x r (hr.imp (fun h ↦ h.trans hε.le) (fun h ↦ (sub_le_self T hε.le).trans h))
  refine ⟨M₀, M₁, hM₀, hM₁, fun x r ↦ ?_, fun x r ↦ ?_, ?_, hout⟩
  · by_cases hr : r ∈ Set.Icc 0 T
    · simpa [Real.norm_eq_abs] using hbd₀ x r hr
    · have hout_r : r ∉ Set.Ioo 0 T := fun h ↦ hr (Set.Ioo_subset_Icc_self h)
      rw [hout x r hout_r, abs_zero]
      exact hM₀
  · rw [hDφ_eq]
    by_cases hr : r ∈ Set.Icc 0 T
    · exact hbd₁ x r hr
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr
      have hev : (fun y : Euc d ↦ φ (y, r)) =ᶠ[𝓝 x] 0 :=
        Filter.Eventually.of_forall fun y ↦
          hzero y r (hr.imp (fun h ↦ h.le.trans hε.le) (fun h ↦ by linarith))
      rw [← hDφ_eq, hev.fderiv_eq]
      simp [hM₁]
  · exact hDφ_cont.congr fun q ↦ (hDφ_eq q.1 q.2).symm

private lemma fwdTimeMoll_C1_step {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Euc d × ℝ → E) (F' : Euc d × ℝ → (Euc d →L[ℝ] E))
    (M₀ M₁ : ℝ) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hF_cont : Continuous F) (hF'_cont : Continuous F')
    (hF_bd : ∀ x r, ‖F (x, r)‖ ≤ M₀)
    (hF'_bd : ∀ x r, ‖F' (x, r)‖ ≤ M₁)
    (hF_diff : ∀ x r, HasFDerivAt (fun y ↦ F (y, r)) (F' (x, r)) x)
    (hF_per : ∀ x r k, F (x + intVec k, r) = F (x, r)) :
    let TF : Euc d × ℝ → E := fun q ↦ fwdTimeMoll ρ (fun r ↦ F (q.1, r)) q.2
    let TF' : Euc d × ℝ → (Euc d →L[ℝ] E) := fun q ↦
      ∫ u : ℝ, fwdTimeKernel ρ u • F' (q.1, q.2 - u)
    ∃ M₀' M₁' : ℝ, 0 ≤ M₀' ∧ 0 ≤ M₁' ∧
      Continuous TF ∧ Continuous TF' ∧
      (∀ x s, ‖TF (x, s)‖ ≤ M₀') ∧ (∀ x s, ‖TF' (x, s)‖ ≤ M₁') ∧
      (∀ x s, HasFDerivAt (fun y ↦ TF (y, s)) (TF' (x, s)) x) ∧
      (∀ x s k, TF (x + intVec k, s) = TF (x, s)) := by
  intro TF TF'
  have hK_int : Integrable (fwdTimeKernel ρ) volume := integrable_fwdTimeKernel hρ
  have hK_cont : Continuous (fwdTimeKernel ρ) := (contDiff_fwdTimeKernel ρ).continuous
  let K_norm := ∫ u : ℝ, ‖fwdTimeKernel ρ u‖
  have hK_nn : 0 ≤ K_norm := integral_nonneg fun u ↦ norm_nonneg _
  have hTF_eq : ∀ x s, TF (x, s) = ∫ u : ℝ, fwdTimeKernel ρ u • F (x, s - u) := fun x s ↦ by
    simp only [TF, fwdTimeMoll_eq_convolution, convolution_def, ContinuousLinearMap.lsmul_apply]
  have hmap_u : ∀ u : ℝ, Continuous (fun q : Euc d × ℝ ↦ (q.1, q.2 - u)) := fun _ ↦
    continuous_fst.prodMk (continuous_snd.sub continuous_const)
  refine ⟨K_norm * M₀, K_norm * M₁, mul_nonneg hK_nn hM₀, mul_nonneg hK_nn hM₁,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hTF_fun : TF = fun q ↦ ∫ u : ℝ, fwdTimeKernel ρ u • F (q.1, q.2 - u) := by
      funext ⟨x, s⟩; exact hTF_eq x s
    rw [hTF_fun]
    refine continuous_iff_continuousAt.mpr fun ⟨x₀, s₀⟩ ↦ ?_
    refine continuousAt_of_dominated
      (F := fun (q : Euc d × ℝ) (u : ℝ) ↦ fwdTimeKernel ρ u • F (q.1, q.2 - u))
      (bound := fun u ↦ ‖fwdTimeKernel ρ u‖ * M₀) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun ⟨x, s⟩ ↦ ?_
      exact (hK_cont.smul (hF_cont.comp (continuous_const.prodMk
        (continuous_const.sub continuous_id)))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ⟨x, s⟩ ↦ ae_of_all _ fun u ↦ ?_
      dsimp only; rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hF_bd x (s - u)) (norm_nonneg _)
    · exact hK_int.norm.mul_const M₀
    · refine ae_of_all _ fun u ↦ ?_
      exact ((continuous_const : Continuous (fun _ : Euc d × ℝ ↦ fwdTimeKernel ρ u)).smul
        (hF_cont.comp (hmap_u u))).continuousAt
  · refine continuous_iff_continuousAt.mpr fun ⟨x₀, s₀⟩ ↦ ?_
    refine continuousAt_of_dominated
      (F := fun (q : Euc d × ℝ) (u : ℝ) ↦ fwdTimeKernel ρ u • F' (q.1, q.2 - u))
      (bound := fun u ↦ ‖fwdTimeKernel ρ u‖ * M₁) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun ⟨x, s⟩ ↦ ?_
      exact (hK_cont.smul (hF'_cont.comp (continuous_const.prodMk
        (continuous_const.sub continuous_id)))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ⟨x, s⟩ ↦ ae_of_all _ fun u ↦ ?_
      dsimp only; rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hF'_bd x (s - u)) (norm_nonneg _)
    · exact hK_int.norm.mul_const M₁
    · refine ae_of_all _ fun u ↦ ?_
      exact ((continuous_const : Continuous (fun _ : Euc d × ℝ ↦ fwdTimeKernel ρ u)).smul
        (hF'_cont.comp (hmap_u u))).continuousAt
  · intro x s
    rw [hTF_eq x s]
    calc ‖∫ u : ℝ, fwdTimeKernel ρ u • F (x, s - u)‖
        ≤ ∫ u : ℝ, ‖fwdTimeKernel ρ u • F (x, s - u)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, ‖fwdTimeKernel ρ u‖ * M₀ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun u ↦ norm_nonneg _)
            (hK_int.norm.mul_const M₀) (ae_of_all _ fun u ↦ ?_)
          dsimp only; rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hF_bd x (s - u)) (norm_nonneg _)
      _ = K_norm * M₀ := integral_mul_const _ _
  · intro x s
    calc ‖TF' (x, s)‖
        ≤ ∫ u : ℝ, ‖fwdTimeKernel ρ u • F' (x, s - u)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, ‖fwdTimeKernel ρ u‖ * M₁ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun u ↦ norm_nonneg _)
            (hK_int.norm.mul_const M₁) (ae_of_all _ fun u ↦ ?_)
          dsimp only; rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hF'_bd x (s - u)) (norm_nonneg _)
      _ = K_norm * M₁ := integral_mul_const _ _
  · intro x s
    have hTF_fun' : (fun y : Euc d ↦ TF (y, s)) =
        fun y ↦ ∫ u : ℝ, fwdTimeKernel ρ u • F (y, s - u) := by
      funext y; exact hTF_eq y s
    rw [hTF_fun']
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F := fun (y : Euc d) (u : ℝ) ↦ fwdTimeKernel ρ u • F (y, s - u))
      (F' := fun (y : Euc d) (u : ℝ) ↦ fwdTimeKernel ρ u • F' (y, s - u))
      (x₀ := x) (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun y ↦
        (hK_cont.smul (hF_cont.comp (continuous_const.prodMk
          (continuous_const.sub continuous_id)))).aestronglyMeasurable)
      ((hK_int.norm.mul_const M₀).mono'
        (hK_cont.smul (hF_cont.comp (continuous_const.prodMk
          (continuous_const.sub continuous_id)))).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hF_bd x (s - u)) (norm_nonneg _)))
      (hK_cont.smul (hF'_cont.comp (continuous_const.prodMk
        (continuous_const.sub continuous_id)))).aestronglyMeasurable
      (ae_of_all _ fun u y _ ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hF'_bd y (s - u)) (norm_nonneg _))
      (hK_int.norm.mul_const M₁)
      (ae_of_all _ fun u y _ ↦ (hF_diff y (s - u)).const_smul (fwdTimeKernel ρ u))
  · intro x s k
    rw [hTF_eq (x + intVec k) s, hTF_eq x s]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by simp only [hF_per x (s - u) k])

private lemma proj_bwdTimeMoll_eq {d : ℕ} (i : Fin d) {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℝ → Euc d} (hg : Integrable g volume) (t : ℝ) :
    (bwdTimeMoll ρ g t) i = bwdTimeMoll ρ (fun s ↦ (g s) i) t := by
  let P_i : Euc d →L[ℝ] ℝ := EuclideanSpace.proj i
  rw [bwdTimeMoll_eq_convolution, bwdTimeMoll_eq_convolution]
  change P_i (∫ u : ℝ, bwdTimeKernel ρ u • g (t - u)) =
    ∫ u : ℝ, bwdTimeKernel ρ u * (g (t - u)) i
  have hcg : Integrable (fun u : ℝ ↦ bwdTimeKernel ρ u • g (t - u)) volume := by
    have h1 := ((hasCompactSupport_bwdTimeKernel hρ).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_bwdTimeKernel ρ).continuous
      hg.locallyIntegrable t)
    simpa [ConvolutionExistsAt, convolution_def] using h1
  rw [← P_i.integral_comp_comm hcg]
  exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [P_i, smul_eq_mul])

private lemma integral_space_time_swap {d : ℕ} {T : ℝ} {f : Euc d × ℝ → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) :
    (∫ s in Set.Ioo 0 T, ∫ x in unitCube d, f (x, s)) =
      ∫ x in unitCube d, ∫ t in Set.Ioo 0 T, f (x, t) := by
  simp_rw [← torusMeasure_eq]
  exact (MeasureTheory.integral_prod_symm f hf).symm.trans (MeasureTheory.integral_prod f hf)

theorem hasCylinderWeakGrad_cylVRho {d : ℕ} {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ)
    {γ : ENNReal} (hγ : 1 ≤ γ) (hγ_top : γ ≠ ⊤) {w : Euc d × ℝ → ℝ}
    (hw : MemCylinderSpaceW1p T γ w) :
    HasCylinderWeakGrad T (cylVRho T ρ w) (cylGradVRho T ρ w) := by
  have hv_res := memLp_cylVRho hρ hγ hγ_top hw.1.aestronglyMeasurable hw.1
  have hv_int : Integrable (cylVRho T ρ w) (cylinderMeasure d T) := hv_res.1.integrable hγ
  have hgv_res := memLp_cylGradVRho hT hρ hγ hγ_top hw
  have hgv_int : Integrable (cylGradVRho T ρ w) (cylinderMeasure d T) := hgv_res.1.integrable hγ
  have hg_cyl := hw.hasCylinderWeakGrad hT
  have hg_lp := hw.memLp_grad hT
  refine ⟨hv_int, hgv_int, fun φ hφ ↦ ?_⟩
  obtain ⟨M₀, M₁, hM₀, hM₁, hbd₀, hbd₁, hcont₁, hout⟩ := test_uniform_C1_bounds hφ
  have hdiff₀ : ∀ x r, HasFDerivAt (fun y : Euc d ↦ φ (y, r))
      (fderiv ℝ (fun y : Euc d ↦ φ (y, r)) x) x := fun x r ↦ by
    have h1 := (hφ.1.1.differentiable (by simp) (x, r)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Euc d ↦ (y, r)) (ContinuousLinearMap.inl ℝ (Euc d) ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const r x)
    have h12 : HasFDerivAt (fun y : Euc d ↦ φ (y, r))
        ((fderiv ℝ φ (x, r)).comp (ContinuousLinearMap.inl ℝ (Euc d) ℝ)) x := h1.comp x h2
    have hfd := h12.fderiv
    rw [hfd]
    exact h12
  have hstep1 := fwdTimeMoll_C1_step hρ φ (fun q ↦ fderiv ℝ (fun y ↦ φ (y, q.2)) q.1)
    M₀ M₁ hM₀ hM₁ hφ.1.1.continuous hcont₁ hbd₀ hbd₁ hdiff₀ hφ.1.2
  obtain ⟨M₀', M₁', hM₀', hM₁', hc₁, hc₁', hb₁, hb₁', hdiff₁, hper₁⟩ := hstep1
  let Ψ₁ : Euc d × ℝ → ℝ := fun q ↦ fwdTimeMoll ρ (fun r ↦ φ (q.1, r)) q.2
  let Ψ₁' : Euc d × ℝ → (Euc d →L[ℝ] ℝ) := fun q ↦
    ∫ u : ℝ, fwdTimeKernel ρ u • fderiv ℝ (fun y ↦ φ (y, q.2 - u)) q.1
  have hstep2 := fwdTimeMoll_C1_step hρ Ψ₁ Ψ₁' M₀' M₁' hM₀' hM₁' hc₁ hc₁' hb₁ hb₁' hdiff₁ hper₁
  obtain ⟨M₀'', M₁'', hM₀'', hM₁'', hc₂, hc₂', hb₂, hb₂', hdiff₂, hper₂⟩ := hstep2
  let Ψ₂ : Euc d × ℝ → ℝ := fun q ↦ fwdTimeMoll ρ (fun r ↦ Ψ₁ (q.1, r)) q.2
  let Ψ₂' : Euc d × ℝ → (Euc d →L[ℝ] ℝ) := fun q ↦
    ∫ u : ℝ, fwdTimeKernel ρ u • Ψ₁' (q.1, q.2 - u)
  have hΨ₂_cd : ∀ s : ℝ, IsPeriodicContDiff 1 (fun x ↦ Ψ₂ (x, s)) := fun s ↦ by
    refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hdiff₂ x s).differentiableAt, ?_⟩,
      fun x k ↦ hper₂ x s k⟩
    have hfderiv_eq : fderiv ℝ (fun y ↦ Ψ₂ (y, s)) = fun x ↦ Ψ₂' (x, s) :=
      funext fun x ↦ (hdiff₂ x s).fderiv
    rw [hfderiv_eq]
    exact hc₂'.comp (continuous_id.prodMk continuous_const)
  have hΨ₂_pd : ∀ i : Fin d, ∀ (x : Euc d) (s : ℝ),
      partialDeriv i (fun y ↦ Ψ₂ (y, s)) x =
        fwdTimeMoll ρ (fwdTimeMoll ρ (fun r ↦ cylPartialDeriv i φ (x, r))) s := fun i x s ↦ by
    let e_i : Euc d := EuclideanSpace.single i 1
    let L_i : (Euc d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e_i
    rw [partialDeriv_apply, (hdiff₂ x s).fderiv]
    have hint1 : Integrable (fun u : ℝ ↦ fwdTimeKernel ρ u • Ψ₁' (x, s - u)) volume :=
      (integrable_fwdTimeKernel hρ).norm.mul_const M₁' |>.mono'
        ((contDiff_fwdTimeKernel ρ).continuous.smul (hc₁'.comp (continuous_const.prodMk
          (continuous_const.sub continuous_id)))).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hb₁' x (s - u)) (norm_nonneg _))
    have h1 : Ψ₂' (x, s) e_i = ∫ u : ℝ, fwdTimeKernel ρ u * (Ψ₁' (x, s - u) e_i) := by
      change L_i (∫ u : ℝ, fwdTimeKernel ρ u • Ψ₁' (x, s - u)) = _
      rw [← L_i.integral_comp_comm hint1]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [L_i, smul_eq_mul])
    have h2 : ∀ r : ℝ, Ψ₁' (x, r) e_i =
        fwdTimeMoll ρ (fun t ↦ cylPartialDeriv i φ (x, t)) r := fun r ↦ by
      have hint0 : Integrable
          (fun u : ℝ ↦ fwdTimeKernel ρ u • fderiv ℝ (fun y ↦ φ (y, r - u)) x) volume :=
        (integrable_fwdTimeKernel hρ).norm.mul_const M₁ |>.mono'
          ((contDiff_fwdTimeKernel ρ).continuous.smul (hcont₁.comp (continuous_const.prodMk
            (continuous_const.sub continuous_id)))).aestronglyMeasurable
          (ae_of_all _ fun u ↦ by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left (hbd₁ x (r - u)) (norm_nonneg _))
      change L_i (∫ u : ℝ, fwdTimeKernel ρ u • fderiv ℝ (fun y ↦ φ (y, r - u)) x) = _
      rw [← L_i.integral_comp_comm hint0]
      simp only [fwdTimeMoll_eq_convolution, convolution_def,
        ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only [e_i, L_i]
      simp [cylPartialDeriv, partialDeriv_apply]
    rw [h1]
    simp only [h2, fwdTimeMoll_eq_convolution, convolution_def,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  ext i
  let P_i : Euc d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hφ1 : IsCylinderContDiff T (((0 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) φ :=
    hφ.1.of_le (by simp : (((0 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  have hintL : Integrable (fun p : Euc d × ℝ ↦ cylVRho T ρ w p • cylGrad φ p)
      (cylinderMeasure d T) := by
    obtain ⟨Mg, _, hMg⟩ := hφ1.grad.bounded_on_Icc
    refine (hv_int.norm.const_mul Mg).mono'
      (hv_res.2.1.smul hφ1.grad.1.continuous.aestronglyMeasurable) ?_
    rw [cylinderMeasure_eq_restrict, ae_restrict_iff' (measurableSet_cylinderSet d T)]
    refine ae_of_all _ fun ⟨x, t⟩ ⟨_, ht⟩ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hMg x t (Set.Ioo_subset_Icc_self ht)) (abs_nonneg _)
  have hintR : Integrable (fun p : Euc d × ℝ ↦ φ p • cylGradVRho T ρ w p)
      (cylinderMeasure d T) :=
    integrable_smul_cylinderContDiff hgv_int (hφ.1.of_le bot_le)
  have hpi_grad : ∀ p : Euc d × ℝ, (cylGrad φ p) i = cylPartialDeriv i φ p := fun p ↦ by
    rw [cylGrad, cylPartialDeriv, gradient_eq_sum_partialDeriv]
    simp [Pi.single_apply]
  change P_i (∫ p in cylinderSet d T, cylVRho T ρ w p • cylGrad φ p) =
      P_i (-∫ p in cylinderSet d T, φ p • cylGradVRho T ρ w p)
  rw [setIntegral_cylinderSet_eq_cylinder, setIntegral_cylinderSet_eq_cylinder,
    map_neg, ← P_i.integral_comp_comm hintL, ← P_i.integral_comp_comm hintR]
  have hintL_i : Integrable (fun p : Euc d × ℝ ↦ cylVRho T ρ w p * cylPartialDeriv i φ p)
      (cylinderMeasure d T) := by
    simpa [P_i, hpi_grad, smul_eq_mul] using P_i.integrable_comp hintL
  have hintR_i : Integrable (fun p : Euc d × ℝ ↦ φ p * (cylGradVRho T ρ w p) i)
      (cylinderMeasure d T) := by
    simpa [P_i, smul_eq_mul] using P_i.integrable_comp hintR
  have hL_eq : ∫ p, P_i (cylVRho T ρ w p • cylGrad φ p) ∂(cylinderMeasure d T) =
      ∫ p, cylVRho T ρ w p * cylPartialDeriv i φ p ∂(cylinderMeasure d T) :=
    integral_congr_ae (ae_of_all _ fun p ↦ by simp [P_i, hpi_grad])
  have hR_eq : ∫ p, P_i (φ p • cylGradVRho T ρ w p) ∂(cylinderMeasure d T) =
      ∫ p, φ p * (cylGradVRho T ρ w p) i ∂(cylinderMeasure d T) :=
    integral_congr_ae (ae_of_all _ fun p ↦ by simp [P_i])
  rw [hL_eq, hR_eq, ← setIntegral_cylinderSet_eq_cylinder, ← setIntegral_cylinderSet_eq_cylinder,
    integral_cylinderSet_eq_space_time hintL_i,
    integral_cylinderSet_eq_space_time hintR_i]
  have hw_int : Integrable w (cylinderMeasure d T) := hw.1.integrable hγ
  have hW₀_int : Integrable (fun q : Euc d × ℝ ↦ zeroExtIoo T (fun s ↦ w (q.1, s)) q.2)
      ((torusMeasure d).prod volume) := integrable_zeroExtIoo_prod hw_int
  have hW₁_int : Integrable (fun q : Euc d × ℝ ↦
      bwdTimeMoll ρ (zeroExtIoo T (fun s ↦ w (q.1, s))) q.2) ((torusMeasure d).prod volume) :=
    integrable_single_bwdTimeMoll_prod hρ hw_int
  have hG₀_vec_int : Integrable (fun q : Euc d × ℝ ↦
      zeroExtIoo T (fun s ↦ cylWeakGrad T w (q.1, s)) q.2) ((torusMeasure d).prod volume) :=
    integrable_zeroExtIoo_prod hg_cyl.2.1
  have hG₁_vec_int : Integrable (fun q : Euc d × ℝ ↦
      bwdTimeMoll ρ (zeroExtIoo T (fun s ↦ cylWeakGrad T w (q.1, s))) q.2)
      ((torusMeasure d).prod volume) := by
    have h_vec := (double_timeConv_props (T := T) (K := bwdTimeKernel ρ)
      (contDiff_bwdTimeKernel ρ).continuous
      (fun hg ↦ by simpa [bwdTimeMoll_eq_convolution] using eLpNorm_bwdTimeMoll_le le_rfl hρ hg)
      hγ hγ_top
      (fun hg ↦ by simpa [bwdTimeMoll_eq_convolution] using eLpNorm_bwdTimeMoll_le hγ hρ hg)
      hg_cyl.2.1.aestronglyMeasurable hg_lp).1
    simpa [bwdTimeMoll_eq_convolution] using h_vec
  have hG₀_int : Integrable (fun q : Euc d × ℝ ↦
      zeroExtIoo T (fun s ↦ (cylWeakGrad T w (q.1, s)) i) q.2) ((torusMeasure d).prod volume) :=
    integrable_zeroExtIoo_prod (P_i.integrable_comp hg_cyl.2.1)
  have hG₁_int : Integrable (fun q : Euc d × ℝ ↦
      bwdTimeMoll ρ (zeroExtIoo T (fun s ↦ (cylWeakGrad T w (q.1, s)) i)) q.2)
      ((torusMeasure d).prod volume) :=
    integrable_single_bwdTimeMoll_prod hρ (P_i.integrable_comp hg_cyl.2.1)
  have hpd_vanish : ∀ x r, r ∉ Set.Ioo 0 T → cylPartialDeriv i φ (x, r) = 0 := fun x r hr ↦ by
    rw [cylPartialDeriv, partialDeriv_apply]
    have hev : (fun y ↦ φ (y, r)) =ᶠ[𝓝 x] 0 :=
      Filter.Eventually.of_forall fun y ↦ hout y r hr
    rw [hev.fderiv_eq]; simp
  have hswap1_int : Integrable (fun q : Euc d × ℝ ↦
      w q * partialDeriv i (fun y ↦ Ψ₂ (y, q.2)) q.1) (cylinderMeasure d T) := by
    refine (hw_int.norm.const_mul M₁'').mono' ?_ ?_
    · refine hw_int.aestronglyMeasurable.mul ?_
      have heq_s : ∀ q : Euc d × ℝ, partialDeriv i (fun y ↦ Ψ₂ (y, q.2)) q.1 =
          Ψ₂' q (EuclideanSpace.single i 1) := fun q ↦ by
        rw [partialDeriv_apply, (hdiff₂ q.1 q.2).fderiv]
      simp_rw [heq_s]
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
        hc₂' |>.aestronglyMeasurable
    · refine ae_of_all _ fun q ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      have hbd_pd : |partialDeriv i (fun y ↦ Ψ₂ (y, q.2)) q.1| ≤ M₁'' := by
        rw [partialDeriv_apply, (hdiff₂ q.1 q.2).fderiv, ← Real.norm_eq_abs]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        have hns : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
          simp [PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) i (1 : ℝ)]
        rw [hns, mul_one]
        exact hb₂' q.1 q.2
      exact mul_le_mul_of_nonneg_right hbd_pd (abs_nonneg _)
  have hswap2_int : Integrable (fun q : Euc d × ℝ ↦
      Ψ₂ q * (cylWeakGrad T w q) i) (cylinderMeasure d T) := by
    have hg_i_int : Integrable (fun q ↦ (cylWeakGrad T w q) i) (cylinderMeasure d T) :=
      P_i.integrable_comp hg_cyl.2.1
    refine (hg_i_int.norm.const_mul M₀'').mono'
      (hc₂.aestronglyMeasurable.mul hg_i_int.aestronglyMeasurable)
      (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hb₂ q.1 q.2) (abs_nonneg _)
  have hL_fwd : (∫ x in unitCube d, ∫ t in Set.Ioo 0 T,
      cylVRho T ρ w (x, t) * cylPartialDeriv i φ (x, t)) =
      ∫ s in Set.Ioo 0 T, ∫ x in unitCube d,
        w (x, s) * partialDeriv i (fun y ↦ Ψ₂ (y, s)) x := by
    rw [integral_space_time_swap hswap1_int]
    simp_rw [← torusMeasure_eq]
    refine integral_congr_ae ?_
    filter_upwards [hW₀_int.prod_right_ae, hW₁_int.prod_right_ae] with x hx0 hx1
    have hpd_int : Integrable (fun r : ℝ ↦ cylPartialDeriv i φ (x, r)) volume := by
      have : (fun r ↦ cylPartialDeriv i φ (x, r)) =
          (Set.Ioo 0 T).indicator (fun r ↦ cylPartialDeriv i φ (x, r)) := by
        funext r; by_cases hr : r ∈ Set.Ioo 0 T
        · simp [hr]
        · simp [hr, hpd_vanish x r hr]
      rw [this, integrable_indicator_iff measurableSet_Ioo]
      refine IntegrableOn.of_bound measure_Ioo_lt_top
        ((hφ1.partialDeriv i).1.continuous.comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        M₁ (ae_of_all _ fun r ↦ ?_)
      rw [Real.norm_eq_abs, cylPartialDeriv, partialDeriv_apply]
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have hns : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
        simp [PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) i (1 : ℝ)]
      rw [hns, mul_one]
      exact hbd₁ x r
    have hfwd1_int : Integrable (fun r : ℝ ↦ fwdTimeMoll ρ (fun t ↦ cylPartialDeriv i φ (x, t)) r)
        volume := by
      have h1 := eLpNorm_fwdTimeMoll_le le_rfl hρ hpd_int.aestronglyMeasurable
      exact memLp_one_iff_integrable.mp
        (h1.trans_lt (memLp_one_iff_integrable.mpr hpd_int).eLpNorm_lt_top)
    have hL_full : (∫ t in Set.Ioo 0 T, cylVRho T ρ w (x, t) * cylPartialDeriv i φ (x, t)) =
        ∫ t : ℝ, cylPartialDeriv i φ (x, t) *
          bwdTimeMoll ρ (bwdTimeMoll ρ (zeroExtIoo T fun s ↦ w (x, s))) t := by
      symm
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ by
        simp [hpd_vanish x t ht])]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [cylVRho, mul_comm]
    rw [hL_full, integral_mul_bwdTimeMoll_eq hρ hpd_int hx1,
      integral_mul_bwdTimeMoll_eq hρ hfwd1_int hx0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo 0 T) (fun s hs ↦ by
      rw [zeroExtIoo_eq_ind, Set.indicator_of_notMem hs]; simp)]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    simp [zeroExtIoo_eq_ind, hs, hΨ₂_pd i x s, Ψ₂, Ψ₁, mul_comm]
  have hR_fwd : (∫ x in unitCube d, ∫ t in Set.Ioo 0 T,
      φ (x, t) * (cylGradVRho T ρ w (x, t)) i) =
      ∫ s in Set.Ioo 0 T, ∫ x in unitCube d,
        Ψ₂ (x, s) * (cylWeakGrad T w (x, s)) i := by
    rw [integral_space_time_swap hswap2_int]
    simp_rw [← torusMeasure_eq]
    refine integral_congr_ae ?_
    filter_upwards [hG₀_int.prod_right_ae, hG₁_int.prod_right_ae,
      hG₀_vec_int.prod_right_ae, hG₁_vec_int.prod_right_ae] with x hx0 hx1 hx0v hx1v
    have hφ_int : Integrable (fun r : ℝ ↦ φ (x, r)) volume := by
      have : (fun r ↦ φ (x, r)) = (Set.Ioo 0 T).indicator (fun r ↦ φ (x, r)) := by
        funext r; by_cases hr : r ∈ Set.Ioo 0 T
        · simp [hr]
        · simp [hr, hout x r hr]
      rw [this, integrable_indicator_iff measurableSet_Ioo]
      exact IntegrableOn.of_bound measure_Ioo_lt_top
        (hφ.1.1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        M₀ (ae_of_all _ fun r ↦ by simpa [Real.norm_eq_abs] using hbd₀ x r)
    have hfwd1_int : Integrable (fun r : ℝ ↦ fwdTimeMoll ρ (fun t ↦ φ (x, t)) r) volume := by
      have h1 := eLpNorm_fwdTimeMoll_le le_rfl hρ hφ_int.aestronglyMeasurable
      exact memLp_one_iff_integrable.mp
        (h1.trans_lt (memLp_one_iff_integrable.mpr hφ_int).eLpNorm_lt_top)
    have hcoord_bwd : ∀ t : ℝ, (cylGradVRho T ρ w (x, t)) i =
        bwdTimeMoll ρ (bwdTimeMoll ρ (zeroExtIoo T fun s ↦ (cylWeakGrad T w (x, s)) i)) t := by
      intro t
      change (bwdTimeMoll ρ (bwdTimeMoll ρ (zeroExtIoo T fun s ↦ cylWeakGrad T w (x, s))) t) i = _
      rw [proj_bwdTimeMoll_eq i hρ hx1v]
      congr 1; ext s
      rw [proj_bwdTimeMoll_eq i hρ hx0v s]
      congr 1; ext r
      rw [zeroExtIoo_eq_ind, zeroExtIoo_eq_ind]
      by_cases hr : r ∈ Set.Ioo 0 T <;> simp [hr]
    have hR_full : (∫ t in Set.Ioo 0 T, φ (x, t) * (cylGradVRho T ρ w (x, t)) i) =
        ∫ t : ℝ, φ (x, t) *
          bwdTimeMoll ρ (bwdTimeMoll ρ (zeroExtIoo T fun s ↦ (cylWeakGrad T w (x, s)) i)) t := by
      symm
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ by simp [hout x t ht])]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [hcoord_bwd t]
    rw [hR_full, integral_mul_bwdTimeMoll_eq hρ hφ_int hx1,
      integral_mul_bwdTimeMoll_eq hρ hfwd1_int hx0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo 0 T) (fun s hs ↦ by
      rw [zeroExtIoo_eq_ind, Set.indicator_of_notMem hs]; simp)]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    simp [zeroExtIoo_eq_ind, hs, Ψ₂, Ψ₁]
  rw [hL_fwd, hR_fwd]
  have hsum_zero : ∫ s in Set.Ioo 0 T,
      ((∫ x in unitCube d, w (x, s) * partialDeriv i (fun y ↦ Ψ₂ (y, s)) x) +
        ∫ x in unitCube d, Ψ₂ (x, s) * (cylWeakGrad T w (x, s)) i) = 0 := by
    have hs_zero : ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)),
        (∫ x in unitCube d, w (x, s) * partialDeriv i (fun y ↦ Ψ₂ (y, s)) x) +
          ∫ x in unitCube d, Ψ₂ (x, s) * (cylWeakGrad T w (x, s)) i = 0 := by
      filter_upwards [hw.ae_slice_memPeriodicW1p hT hγ hγ_top] with s ⟨hs_w1p, hs_grad⟩
      have hpw : HasPeriodicWeakGrad (fun x ↦ w (x, s)) (periodicWeakGrad fun x ↦ w (x, s)) :=
        hs_w1p.hasPeriodicWeakGrad
      have hweak_i := hpw.integral_mul_partialDeriv (hΨ₂_cd s) i
      have h2 : (∫ x in unitCube d, Ψ₂ (x, s) * periodicWeakGrad (fun y ↦ w (y, s)) x i) =
          ∫ x in unitCube d, Ψ₂ (x, s) * (cylWeakGrad T w (x, s)) i := by
        simp_rw [← torusMeasure_eq]
        refine integral_congr_ae ?_
        filter_upwards [hs_grad] with x hx
        simp [hx]
      rw [h2] at hweak_i
      linarith
    exact integral_eq_zero_of_ae hs_zero
  have hint1 : Integrable
      (fun s ↦ ∫ x in unitCube d, w (x, s) * partialDeriv i (fun y ↦ Ψ₂ (y, s)) x)
      (volume.restrict (Set.Ioo 0 T)) := by
    simpa [← torusMeasure_eq] using hswap1_int.integral_prod_right
  have hint2 : Integrable (fun s ↦ ∫ x in unitCube d, Ψ₂ (x, s) * (cylWeakGrad T w (x, s)) i)
      (volume.restrict (Set.Ioo 0 T)) := by
    simpa [← torusMeasure_eq] using hswap2_int.integral_prod_right
  rw [integral_add hint1 hint2] at hsum_zero
  linarith

theorem cylWeakGrad_cylVRho_ae_eq {d : ℕ} {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ)
    {γ : ENNReal} (hγ : 1 ≤ γ) (hγ_top : γ ≠ ⊤) {w : Euc d × ℝ → ℝ}
    (hw : MemCylinderSpaceW1p T γ w) :
    cylWeakGrad T (cylVRho T ρ w) =ᵐ[cylinderMeasure d T] cylGradVRho T ρ w :=
  (hasCylinderWeakGrad_cylVRho hT hρ hγ hγ_top hw).cylWeakGrad_ae_eq hT

end WeakGradCylVRho

end Papers.arxiv_2604_00681
