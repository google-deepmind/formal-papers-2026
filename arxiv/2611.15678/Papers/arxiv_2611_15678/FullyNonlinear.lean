/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim,
   Hung V. Tran, Yuming P. Zhang, "Newton's Method and Policy Iterations for Viscous
   Hamilton--Jacobi Equations", arXiv:2611.15678 (v2), https://arxiv.org/abs/2611.15678.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_15678.FullyNonlinearSetup
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5: Fully Nonlinear Parabolic Equations (Theorem 5.1)

This file formalizes Theorem 5.1 (`thm:main3`, `GGKTZ_revised.tex:1252-1396`):
under `AssumpFN F lam Lam`,
if `u ∈ X_T` solves `u_t + F(x, Du, D^2 u) = 0` classically and `‖u^0 - u‖_{X_T} ≤ δ₀`, then the
fully nonlinear Newton iterates `(u^k)` converge quadratically in `X_T` (and in `paperXTNorm`).
We also provide the unconditional non-degenerate witness `witness_section_5`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_15678

open Set Metric MeasureTheory Filter TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
  ContinuousLinearMap
open scoped NNReal Real InnerProductSpace BigOperators BoundedContinuousFunction

section TaylorNormed

/-- Integral Taylor remainder in any real normed space `G`: for `f ∈ C²(G, ℝ)`,
`f (p₀ + w) - f p₀ - fderiv ℝ f p₀ w =`
`∫ s in (0 : ℝ)..1, (1 - s) * fderiv ℝ (fderiv ℝ f) (p₀ + s • w) w w`. -/
theorem taylor_remainder_integral_normed {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G → ℝ} (hf : ContDiff ℝ 2 f) (p₀ w : G) :
    f (p₀ + w) - f p₀ - fderiv ℝ f p₀ w =
      ∫ s in (0 : ℝ)..1, (1 - s) * fderiv ℝ (fderiv ℝ f) (p₀ + s • w) w w := by
  have hfd1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hf_da : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfd_da : Differentiable ℝ (fderiv ℝ f) := hfd1.differentiable (by norm_num)
  let φ : ℝ → ℝ := fun s ↦ f (p₀ + s • w) + (1 - s) * fderiv ℝ f (p₀ + s • w) w
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt φ
      ((1 - s) * fderiv ℝ (fderiv ℝ f) (p₀ + s • w) w w) s := by
    intro s _
    have hline : HasDerivAt (fun t : ℝ ↦ p₀ + t • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add p₀
    have hf_s : HasDerivAt (fun t : ℝ ↦ f (p₀ + t • w)) (fderiv ℝ f (p₀ + s • w) w) s :=
      (hf_da (p₀ + s • w)).hasFDerivAt.comp_hasDerivAt s hline
    have hfd_s : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (p₀ + t • w))
        (fderiv ℝ (fderiv ℝ f) (p₀ + s • w) w) s :=
      (hfd_da (p₀ + s • w)).hasFDerivAt.comp_hasDerivAt s hline
    have hfd_eval : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (p₀ + t • w) w)
        (fderiv ℝ (fderiv ℝ f) (p₀ + s • w) w w) s := by
      simpa using hfd_s.clm_apply (hasDerivAt_const s w)
    have hmul : HasDerivAt (fun t : ℝ ↦ (1 - t) * fderiv ℝ f (p₀ + t • w) w)
        ((-1) * fderiv ℝ f (p₀ + s • w) w +
          (1 - s) * fderiv ℝ (fderiv ℝ f) (p₀ + s • w) w w) s :=
      ((hasDerivAt_id s).const_sub 1).mul hfd_eval
    convert hf_s.add hmul using 1
    ring
  have hcont : Continuous (fun s : ℝ ↦ (1 - s) * fderiv ℝ (fderiv ℝ f) (p₀ + s • w) w w) := by
    have hcont_d2 : Continuous (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ f) (p₀ + s • w)) :=
      (hfd1.continuous_fderiv (by norm_num)).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hcont_eval1 : Continuous (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ f) (p₀ + s • w) w) :=
      hcont_d2.clm_apply continuous_const
    have hcont_eval2 : Continuous (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ f) (p₀ + s • w) w w) :=
      hcont_eval1.clm_apply continuous_const
    exact (continuous_const.sub continuous_id).mul hcont_eval2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have h0 : φ 0 = f p₀ + fderiv ℝ f p₀ w := by simp [φ]
  have h1 : φ 1 = f (p₀ + w) := by simp [φ]
  rw [hftc, h1, h0]
  ring

end TaylorNormed

section RemainderEstimate

private lemma abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) (le_refl |c|))

private lemma integral_one_sub_unit : ∫ s in (0 : ℝ)..1, (1 - s) = (1 / 2 : ℝ) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ 2 / 2) (1 - s) s :=
    fun s _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - s) ^ 1 * (-1)) s :=
        ((hasDerivAt_id s).const_sub 1).pow 2
      convert (h1.neg.div_const 2) using 1
      ring
  have hi : IntervalIntegrable (fun s : ℝ ↦ 1 - s) volume 0 1 :=
    (continuous_const.sub continuous_id).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  norm_num

private lemma fn_taylor_remainder_pt
    {n : ℕ} {T : ℝ} {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    (z z_k w : Slab n T → Euc n × SymMat n) (hw : ∀ p, w p = z p - z_k p) (p : Slab n T) :
    F (slabSpace p) (z p).1 (z p).2 - F (slabSpace p) (z_k p).1 (z_k p).2 -
        ⟪gradPF F (slabSpace p) (z_k p).1 (z_k p).2, (w p).1⟫_ℝ -
      (gradXF F (slabSpace p) (z_k p).1 (z_k p).2).frobInner (w p).2 =
      ∫ s in (0 : ℝ)..1,
        (1 - s) * hessJetF F (slabSpace p) ((z_k p + s • w p).1) ((z_k p + s • w p).2)
          (w p) (w p) := by
  have hpx_cd : ContDiff ℝ 2 (fun q' : Euc n × SymMat n ↦ F (slabSpace p) q'.1 q'.2) :=
    (contDiff_fn_x_fixed hF.smooth (slabSpace p)).of_le (by norm_num)
  have htay := taylor_remainder_integral_normed hpx_cd (z_k p) (w p)
  have hgrad : fderiv ℝ (fun q' : Euc n × SymMat n ↦ F (slabSpace p) q'.1 q'.2) (z_k p) (w p) =
      ⟪gradPF F (slabSpace p) (z_k p).1 (z_k p).2, (w p).1⟫_ℝ +
        (gradXF F (slabSpace p) (z_k p).1 (z_k p).2).frobInner (w p).2 :=
    fderiv_px_eq_grad (hF.smooth.differentiable (by norm_num)) (slabSpace p)
      (z_k p).1 (z_k p).2 (w p).1 (w p).2
  have hadd : z_k p + w p = z p := by
    rw [hw p]
    exact add_sub_cancel (z_k p) (z p)
  rw [hadd, hgrad] at htay
  have hsub :
      F (slabSpace p) (z p).1 (z p).2 - F (slabSpace p) (z_k p).1 (z_k p).2 -
          ⟪gradPF F (slabSpace p) (z_k p).1 (z_k p).2, (w p).1⟫_ℝ -
        (gradXF F (slabSpace p) (z_k p).1 (z_k p).2).frobInner (w p).2 =
        F (slabSpace p) (z p).1 (z p).2 - F (slabSpace p) (z_k p).1 (z_k p).2 -
          (⟪gradPF F (slabSpace p) (z_k p).1 (z_k p).2, (w p).1⟫_ℝ +
            (gradXF F (slabSpace p) (z_k p).1 (z_k p).2).frobInner (w p).2) := by
    ring
  rw [hsub, htay]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [hessJetF_def, Prod.mk.eta]

private lemma convex_comb_norm_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖a + s • (b - a)‖ ≤ R := by
  have hconv : a + s • (b - a) = (1 - s) • a + s • b := by module
  rw [hconv]
  calc ‖(1 - s) • a + s • b‖
      ≤ ‖(1 - s) • a‖ + ‖s • b‖ := norm_add_le _ _
    _ = (1 - s) * ‖a‖ + s * ‖b‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs.2),
          norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    _ ≤ (1 - s) * R + s * R :=
        add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hs.2))
          (mul_le_mul_of_nonneg_left hb hs.1)
    _ = R := by ring

private lemma fn_taylor_remainder_sup
    {n : ℕ} {T : ℝ} {F : Euc n → Euc n → SymMat n → ℝ}
    {B R K_jet ρ : ℝ} (hB0 : 0 ≤ B)
    (hB_hess : ∀ (x p : Euc n) (X : SymMat n),
      ‖p‖ < R + 1 → ‖X‖ < R + 1 → ‖hessJetF F x p X‖ ≤ B)
    {z z_k w : Slab n T → Euc n × SymMat n} (hw : ∀ p, w p = z p - z_k p)
    (hz_bdd : ∀ p, ‖z p‖ ≤ R) (hzk_bdd : ∀ p, ‖z_k p‖ ≤ R)
    (hw_bdd : ∀ p, ‖w p‖ ≤ K_jet * ρ) (hK_nn : 0 ≤ K_jet) (hρ_nn : 0 ≤ ρ)
    (p : Slab n T) :
    |∫ s in (0 : ℝ)..1,
        (1 - s) * hessJetF F (slabSpace p) ((z_k p + s • w p).1) ((z_k p + s • w p).2)
          (w p) (w p)| ≤
      (B * K_jet ^ 2 / 2) * ρ ^ 2 := by
  have hbound_s : ∀ s ∈ Ioc (0 : ℝ) 1,
      ‖(1 - s) * hessJetF F (slabSpace p) ((z_k p + s • w p).1) ((z_k p + s • w p).2)
          (w p) (w p)‖ ≤
        (1 - s) * (B * (K_jet * ρ) ^ 2) := by
    intro s hs
    have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have hzs : ‖z_k p + s • w p‖ ≤ R := by
      simpa only [hw p] using convex_comb_norm_le (hzk_bdd p) (hz_bdd p) hsIcc
    have hb : ‖hessJetF F (slabSpace p) (z_k p + s • w p).1 (z_k p + s • w p).2‖ ≤ B :=
      hB_hess (slabSpace p) _ _ ((norm_fst_le _).trans_lt (hzs.trans_lt (by linarith)))
        ((norm_snd_le _).trans_lt (hzs.trans_lt (by linarith)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 hs.2)]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hs.2)
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    have hwp := hw_bdd p
    have hmul : ‖hessJetF F (slabSpace p) (z_k p + s • w p).1 (z_k p + s • w p).2‖ *
          ‖w p‖ * ‖w p‖ ≤ B * (K_jet * ρ) * (K_jet * ρ) :=
      mul_le_mul (mul_le_mul hb hwp (norm_nonneg _) hB0) hwp (norm_nonneg _)
        (mul_nonneg hB0 (mul_nonneg hK_nn hρ_nn))
    exact hmul.trans_eq (by ring)
  have hint1 := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (MeasureTheory.ae_of_all _ hbound_s)
    (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable
      (μ := volume) 0 1)
  have hint2 : ∫ s in (0 : ℝ)..1, (1 - s) * (B * (K_jet * ρ) ^ 2) =
      (B * K_jet ^ 2 / 2) * ρ ^ 2 := by
    rw [intervalIntegral.integral_mul_const]
    rw [integral_one_sub_unit]
    ring
  simpa only [Real.norm_eq_abs] using hint1.trans_eq hint2

private lemma fn_taylor_remainder_holder_integrand
    {n : ℕ} {T : ℝ} {α : ℝ≥0} {F : Euc n → Euc n → SymMat n → ℝ}
    {B R K_jet ρ : ℝ} (hB0 : 0 ≤ B) (hR_nn : 0 ≤ R) (hK_nn : 0 ≤ K_jet) (hρ_nn : 0 ≤ ρ)
    (hdiff_hess : Differentiable ℝ (fun q : Euc n × Euc n × SymMat n ↦ hessJetF F q.1 q.2.1 q.2.2))
    (hB_hess : ∀ (x p : Euc n) (X : SymMat n),
      ‖p‖ < R + 1 → ‖X‖ < R + 1 → ‖hessJetF F x p X‖ ≤ B)
    (hB_dhess : ∀ (x p : Euc n) (X : SymMat n),
      ‖p‖ < R + 1 → ‖X‖ < R + 1 →
        ‖fderiv ℝ (fun q : Euc n × Euc n × SymMat n ↦ hessJetF F q.1 q.2.1 q.2.2) (x, p, X)‖ ≤ B)
    {z z_k w : Slab n T → Euc n × SymMat n} (hw : ∀ p, w p = z p - z_k p)
    (hz_bdd : ∀ p, ‖z p‖ ≤ R) (hzk_bdd : ∀ p, ‖z_k p‖ ≤ R)
    (hz_hol : ∀ p q, ‖z p - z q‖ ≤ R * dist p q ^ (α : ℝ))
    (hzk_hol : ∀ p q, ‖z_k p - z_k q‖ ≤ R * dist p q ^ (α : ℝ))
    (hw_bdd : ∀ p, ‖w p‖ ≤ K_jet * ρ)
    (hw_hol : ∀ p q, ‖w p - w q‖ ≤ K_jet * ρ * dist p q ^ (α : ℝ))
    {p q : Slab n T} (hx : ‖slabSpace p - slabSpace q‖ ≤ dist p q ^ (α : ℝ))
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ‖(1 - s) * hessJetF F (slabSpace p) (z_k p + s • w p).1 (z_k p + s • w p).2 (w p) (w p) -
      (1 - s) * hessJetF F (slabSpace q) (z_k q + s • w q).1 (z_k q + s • w q).2 (w q) (w q)‖ ≤
      (1 - s) * ((4 * B * (1 + R) * K_jet ^ 2 + 4 * B * K_jet ^ 2) *
        ρ ^ 2 * dist p q ^ (α : ℝ)) := by
  have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  let Hp := hessJetF F (slabSpace p) (z_k p + s • w p).1 (z_k p + s • w p).2
  let Hq := hessJetF F (slabSpace q) (z_k q + s • w q).1 (z_k q + s • w q).2
  have hsplit : (1 - s) * Hp (w p) (w p) - (1 - s) * Hq (w q) (w q) =
      (1 - s) * ((Hp - Hq) (w p) (w p) + Hq (w p - w q) (w p) + Hq (w q) (w p - w q)) := by
    simp only [_root_.sub_apply, map_sub]
    ring
  rw [hsplit, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 hs.2)]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hs.2)
  have hzs_p : ‖z_k p + s • w p‖ ≤ R := by
    simpa only [hw p] using convex_comb_norm_le (hzk_bdd p) (hz_bdd p) hsIcc
  have hzs_q : ‖z_k q + s • w q‖ ≤ R := by
    simpa only [hw q] using convex_comb_norm_le (hzk_bdd q) (hz_bdd q) hsIcc
  have hzs_diff : ‖(z_k p + s • w p) - (z_k q + s • w q)‖ ≤ R * dist p q ^ (α : ℝ) := by
    have hconv : (z_k p + s • w p) - (z_k q + s • w q) =
        (1 - s) • (z_k p - z_k q) + s • (z p - z q) := by
      rw [hw p, hw q]
      module
    rw [hconv]
    calc ‖(1 - s) • (z_k p - z_k q) + s • (z p - z q)‖
        ≤ ‖(1 - s) • (z_k p - z_k q)‖ + ‖s • (z p - z q)‖ := norm_add_le _ _
      _ = (1 - s) * ‖z_k p - z_k q‖ + s * ‖z p - z q‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs.2),
            norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1.le]
      _ ≤ (1 - s) * (R * dist p q ^ (α : ℝ)) + s * (R * dist p q ^ (α : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hzk_hol p q) (sub_nonneg.2 hs.2))
            (mul_le_mul_of_nonneg_left (hz_hol p q) hs.1.le)
      _ = R * dist p q ^ (α : ℝ) := by ring
  have hlipH : ‖Hp - Hq‖ ≤ 2 * B * (1 + R) * dist p q ^ (α : ℝ) := by
    have hmv := lipschitz_on_fnSlabBall hdiff_hess hR_nn hB0 hB_dhess
      (x₁ := slabSpace p) (x₂ := slabSpace q) hzs_p hzs_q
    refine hmv.trans ?_
    have hsum : ‖slabSpace p - slabSpace q‖ + ‖(z_k p + s • w p) - (z_k q + s • w q)‖ ≤
        (1 + R) * dist p q ^ (α : ℝ) :=
      (add_le_add hx hzs_diff).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  have hd_nn : 0 ≤ dist p q ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
  have hT1 : |(Hp - Hq) (w p) (w p)| ≤
      (2 * B * (1 + R) * K_jet ^ 2) * ρ ^ 2 * dist p q ^ (α : ℝ) := by
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm₂ (Hp - Hq) (w p) (w p)).trans ?_
    have h1 := mul_le_mul hlipH (hw_bdd p) (norm_nonneg _) (by positivity)
    exact (mul_le_mul h1 (hw_bdd p) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hHq : ‖Hq‖ ≤ B := hB_hess (slabSpace q) _ _
    ((norm_fst_le _).trans_lt (hzs_q.trans_lt (by linarith)))
    ((norm_snd_le _).trans_lt (hzs_q.trans_lt (by linarith)))
  have hT2 : |Hq (w p - w q) (w p)| ≤ (B * K_jet ^ 2) * ρ ^ 2 * dist p q ^ (α : ℝ) := by
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm₂ Hq (w p - w q) (w p)).trans ?_
    have h1 := mul_le_mul hHq (hw_hol p q) (norm_nonneg _) hB0
    exact (mul_le_mul h1 (hw_bdd p) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hT3 : |Hq (w q) (w p - w q)| ≤ (B * K_jet ^ 2) * ρ ^ 2 * dist p q ^ (α : ℝ) := by
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm₂ Hq (w q) (w p - w q)).trans ?_
    have h1 := mul_le_mul hHq (hw_bdd q) (norm_nonneg _) hB0
    exact (mul_le_mul h1 (hw_hol p q) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hB1 : 0 ≤ B * (1 + R) * K_jet ^ 2 := by positivity
  have hB2 : 0 ≤ B * K_jet ^ 2 := by positivity
  calc |(Hp - Hq) (w p) (w p) + Hq (w p - w q) (w p) + Hq (w q) (w p - w q)|
      ≤ |(Hp - Hq) (w p) (w p)| + |Hq (w p - w q) (w p)| + |Hq (w q) (w p - w q)| :=
        abs_add_three_le _ _ _
    _ ≤ (2 * B * (1 + R) * K_jet ^ 2) * ρ ^ 2 * dist p q ^ (α : ℝ) +
          (B * K_jet ^ 2) * ρ ^ 2 * dist p q ^ (α : ℝ) +
          (B * K_jet ^ 2) * ρ ^ 2 * dist p q ^ (α : ℝ) :=
        add_le_add (add_le_add hT1 hT2) hT3
    _ = (2 * B * (1 + R) * K_jet ^ 2 + 2 * B * K_jet ^ 2) * ρ ^ 2 * dist p q ^ (α : ℝ) := by
        ring
    _ ≤ (4 * B * (1 + R) * K_jet ^ 2 + 4 * B * K_jet ^ 2) * ρ ^ 2 * dist p q ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hB1, hB2])
          (sq_nonneg _)) hd_nn

private theorem exists_fn_quadratic_remainder_bound
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    {g : InitSpace n α} {u : XT n hT α} (_hu : IsClassicalFNSol F g u) :
    ∃ (C_Q M_coeff : ℝ), 0 ≤ C_Q ∧ 0 ≤ M_coeff ∧
      ∀ (u_k : XT n hT α), ‖u_k - u‖ ≤ 1 →
        (∀ i j : Fin n, ‖fnDiffCoeff hα₁.le hF u_k i j‖ ≤ M_coeff) ∧
        (∀ i : Fin n, ‖fnDriftCoeff hα₁.le hF u_k i‖ ≤ M_coeff) ∧
        ∃ Q_k : HolderSpace α (Slab n T) ℝ,
          (∀ p : Slab n T, Q_k p =
            F (slabSpace p) (gradVec u p) (hessSymMat u p) -
              F (slabSpace p) (gradVec u_k p) (hessSymMat u_k p) -
              ⟪gradPF F (slabSpace p) (gradVec u_k p) (hessSymMat u_k p),
                gradVec u p - gradVec u_k p⟫_ℝ -
              SymMat.frobInner (gradXF F (slabSpace p) (gradVec u_k p) (hessSymMat u_k p))
                (hessSymMat u p - hessSymMat u_k p)) ∧
          ‖Q_k‖ ≤ C_Q * ‖u_k - u‖ ^ 2 := by
  let R₀ : ℝ := ‖u‖ + 1
  have hR₀ : 0 ≤ R₀ := by positivity
  obtain ⟨M_coeff, hM0, hM⟩ := exists_norm_fnDiff_drift_le (hT := hT) hα₁.le hF R₀
  let K_jet : ℝ := ‖(gradVecHolderL (n := n) (hT := hT) hα₁.le :
    XT n hT α →L[ℝ] HolderSpace α (Slab n T) (Euc n))‖ + (n : ℝ)
  have hK_nn : 0 ≤ K_jet := add_nonneg (norm_nonneg _) (Nat.cast_nonneg n)
  let R : ℝ := K_jet * R₀
  have hR_nn : 0 ≤ R := mul_nonneg hK_nn hR₀
  obtain ⟨B, hB0, hB⟩ := hF.local_C1_bound (R + 1) (add_pos_of_nonneg_of_pos hR_nn zero_lt_one)
  have hdiff_hess : Differentiable ℝ
      (fun q : Euc n × Euc n × SymMat n ↦ hessJetF F q.1 q.2.1 q.2.2) :=
    (contDiff_hessJetF hF.smooth).differentiable (by norm_num)
  let C_Q : ℝ := B * K_jet ^ 2 / 2 +
    max (B * K_jet ^ 2) (2 * B * (1 + R) * K_jet ^ 2 + 2 * B * K_jet ^ 2)
  have hCQ0 : 0 ≤ C_Q := by
    have h1 : 0 ≤ B * K_jet ^ 2 / 2 := by positivity
    have h2 : 0 ≤ B * K_jet ^ 2 := by positivity
    exact add_nonneg h1 (le_max_of_le_left h2)
  refine ⟨C_Q, M_coeff, hCQ0, hM0, fun u_k huk ↦ ?_⟩
  let d : XT n hT α := u - u_k
  have hd_norm : ‖d‖ = ‖u_k - u‖ := by rw [← norm_neg (u_k - u), neg_sub]
  have huk_norm : ‖u_k‖ ≤ R₀ := by
    have htri := norm_add_le (u_k - u) u
    rw [sub_add_cancel u_k u] at htri
    have h1 : ‖u_k - u‖ + ‖u‖ ≤ 1 + ‖u‖ := add_le_add huk (le_refl _)
    exact (htri.trans h1).trans_eq (by dsimp [R₀]; ring)
  have hu_norm : ‖u‖ ≤ R₀ := le_add_of_le_of_nonneg (le_refl _) zero_le_one
  have hcoeff := hM u_k huk_norm
  refine ⟨hcoeff.1, hcoeff.2, ?_⟩
  have jbu := jetPair_bounds hα₁.le u
  have jbuk := jetPair_bounds hα₁.le u_k
  have jbd := jetPair_bounds hα₁.le d
  let z : Slab n T → Euc n × SymMat n := fun p ↦ (gradVec u p, hessSymMat u p)
  let z_k : Slab n T → Euc n × SymMat n := fun p ↦ (gradVec u_k p, hessSymMat u_k p)
  let w : Slab n T → Euc n × SymMat n := fun p ↦ z p - z_k p
  have hw_eq : ∀ p : Slab n T, w p = (gradVec d p, hessSymMat d p) := fun p ↦
    Prod.ext (gradVec_sub u u_k p).symm (hessSymMat_sub u u_k p).symm
  have hz_bdd : ∀ p, ‖z p‖ ≤ R := fun p ↦
    (jbu.2.2.1 p).trans (mul_le_mul_of_nonneg_left hu_norm hK_nn)
  have hzk_bdd : ∀ p, ‖z_k p‖ ≤ R := fun p ↦
    (jbuk.2.2.1 p).trans (mul_le_mul_of_nonneg_left huk_norm hK_nn)
  have hzk_hol : ∀ p q, ‖z_k p - z_k q‖ ≤ R * dist p q ^ (α : ℝ) := fun p q ↦
    (jbuk.2.2.2 p q).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huk_norm hK_nn)
        (Real.rpow_nonneg dist_nonneg _))
  have hz_hol : ∀ p q, ‖z p - z q‖ ≤ R * dist p q ^ (α : ℝ) := fun p q ↦
    (jbu.2.2.2 p q).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_norm hK_nn)
        (Real.rpow_nonneg dist_nonneg _))
  have hw_bdd : ∀ p, ‖w p‖ ≤ K_jet * ‖u_k - u‖ := fun p ↦ by
    rw [hw_eq p, ← hd_norm]
    exact jbd.2.2.1 p
  have hw_hol : ∀ p q, ‖w p - w q‖ ≤ K_jet * ‖u_k - u‖ * dist p q ^ (α : ℝ) := fun p q ↦ by
    rw [hw_eq p, hw_eq q, ← hd_norm]
    exact jbd.2.2.2 p q
  let qFun : Slab n T → ℝ := fun p ↦
    F (slabSpace p) (z p).1 (z p).2 - F (slabSpace p) (z_k p).1 (z_k p).2 -
      ⟪gradPF F (slabSpace p) (z_k p).1 (z_k p).2, (w p).1⟫_ℝ -
      (gradXF F (slabSpace p) (z_k p).1 (z_k p).2).frobInner (w p).2
  have hqFun_int : ∀ p : Slab n T, qFun p = ∫ s in (0 : ℝ)..1,
      (1 - s) * hessJetF F (slabSpace p) ((z_k p + s • w p).1) ((z_k p + s • w p).2)
        (w p) (w p) :=
    fn_taylor_remainder_pt hF z z_k w (fun _ ↦ rfl)
  let M : ℝ := (B * K_jet ^ 2 / 2) * ‖u_k - u‖ ^ 2
  have hM_nn : 0 ≤ M := by positivity
  have hq_sup : ∀ p : Slab n T, |qFun p| ≤ M := fun p ↦ by
    rw [hqFun_int p]
    exact fn_taylor_remainder_sup hB0 (fun a b Y hb hY ↦ (hB a b Y hb hY).2.2.2.2.2.2.1)
      (fun _ ↦ rfl) hz_bdd hzk_bdd hw_bdd hK_nn (norm_nonneg _) p
  let K : ℝ := max (2 * M)
    ((2 * B * (1 + R) * K_jet ^ 2 + 2 * B * K_jet ^ 2) * ‖u_k - u‖ ^ 2)
  have hK_nn_loc : 0 ≤ K := le_max_of_le_left (by positivity)
  let Knn : ℝ≥0 := ⟨K, hK_nn_loc⟩
  have hhol : HolderWith Knn α qFun := by
    refine holderWith_of_norm_le fun p q ↦ ?_
    change |qFun p - qFun q| ≤ K * dist p q ^ (α : ℝ)
    by_cases hpq : dist p q ≤ 1
    · have hx : ‖slabSpace p - slabSpace q‖ ≤ dist p q ^ (α : ℝ) := by
        have hdx : ‖slabSpace p - slabSpace q‖ ≤ dist p q := by
          simpa [dist_eq_norm] using dist_slabSpace_le p q
        by_cases h0 : dist p q = 0
        · rw [le_antisymm (hdx.trans_eq h0) (norm_nonneg _)]
          exact Real.rpow_nonneg dist_nonneg _
        · have hpos : 0 < dist p q := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
          calc ‖slabSpace p - slabSpace q‖ ≤ dist p q := hdx
            _ = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ dist p q ^ (α : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hpq hα₁.le
      rw [hqFun_int p, hqFun_int q]
      have hcont_fn : ∀ r : Slab n T, Continuous (fun s : ℝ ↦
          (1 - s) * hessJetF F (slabSpace r)
            (z_k r + s • w r).1 (z_k r + s • w r).2 (w r) (w r)) := fun r ↦
        (continuous_const.sub continuous_id).mul
          ((((contDiff_hessJetF hF.smooth).continuous.comp
            (continuous_const.prodMk (continuous_const.add
              (continuous_id.smul continuous_const)))).clm_apply
            continuous_const).clm_apply continuous_const)
      rw [← intervalIntegral.integral_sub
        ((hcont_fn p).intervalIntegrable 0 1) ((hcont_fn q).intervalIntegrable 0 1)]
      have hdiff_s : ∀ s ∈ Ioc (0 : ℝ) 1,
          ‖(1 - s) * hessJetF F (slabSpace p) (z_k p + s • w p).1 (z_k p + s • w p).2
              (w p) (w p) -
            (1 - s) * hessJetF F (slabSpace q) (z_k q + s • w q).1 (z_k q + s • w q).2
              (w q) (w q)‖ ≤
            (1 - s) * ((4 * B * (1 + R) * K_jet ^ 2 + 4 * B * K_jet ^ 2) *
              ‖u_k - u‖ ^ 2 * dist p q ^ (α : ℝ)) := fun s hs ↦
        fn_taylor_remainder_holder_integrand hB0 hR_nn hK_nn (norm_nonneg _) hdiff_hess
          (fun a b Y hb hY ↦ (hB a b Y hb hY).2.2.2.2.2.2.1)
          (fun a b Y hb hY ↦ (hB a b Y hb hY).2.2.2.2.2.2.2)
          (fun _ ↦ rfl) hz_bdd hzk_bdd hz_hol hzk_hol hw_bdd hw_hol hx hs
      have hint1 := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (MeasureTheory.ae_of_all _ hdiff_s)
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable
          (μ := volume) 0 1)
      have hint2 : ∫ s in (0 : ℝ)..1, (1 - s) * ((4 * B * (1 + R) * K_jet ^ 2 + 4 * B * K_jet ^ 2) *
          ‖u_k - u‖ ^ 2 * dist p q ^ (α : ℝ)) =
          ((2 * B * (1 + R) * K_jet ^ 2 + 2 * B * K_jet ^ 2) * ‖u_k - u‖ ^ 2) *
            dist p q ^ (α : ℝ) := by
        rw [intervalIntegral.integral_mul_const]
        rw [integral_one_sub_unit]
        ring
      have hres := hint1.trans_eq hint2
      simp only [Real.norm_eq_abs] at hres
      exact hres.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
    · have hgt : (1 : ℝ) ≤ dist p q := (not_le.mp hpq).le
      have hrpow : (1 : ℝ) ≤ dist p q ^ (α : ℝ) := Real.one_le_rpow hgt α.2
      calc |qFun p - qFun q| ≤ |qFun p| + |qFun q| := abs_sub _ _
        _ ≤ M + M := add_le_add (hq_sup p) (hq_sup q)
        _ = (2 * M) * 1 := by ring
        _ ≤ (2 * M) * dist p q ^ (α : ℝ) := mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ ≤ K * dist p q ^ (α : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg dist_nonneg _)
  have hcont_q : Continuous qFun := hhol.continuous hα₀
  let qBCF : Slab n T →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup qFun hcont_q M fun p ↦ by
      simpa [Real.norm_eq_abs] using hq_sup p
  have hqmem : MemHolder α (qBCF : Slab n T → ℝ) := by
    rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    exact hhol.memHolder
  let Q_k : HolderSpace α (Slab n T) ℝ := HolderSpace.ofBoundedContinuousFunction qBCF hqmem
  have hQ_pt : ∀ p : Slab n T, Q_k p = qFun p := fun p ↦ by
    change (HolderSpace.ofBoundedContinuousFunction qBCF hqmem) p = qFun p
    rw [HolderSpace.ofBoundedContinuousFunction_apply,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  refine ⟨Q_k, fun p ↦ ?_, ?_⟩
  · rw [hQ_pt p]
    dsimp [qFun, z, z_k, w]
  · refine (HolderSpace.norm_le_of_norm_le_of_holderWith hM_nn
      (fun p ↦ by simpa [hQ_pt p, Real.norm_eq_abs] using hq_sup p)
      (by simpa [funext hQ_pt] using hhol)).trans ?_
    have hK_le : K ≤ max (B * K_jet ^ 2)
        (2 * B * (1 + R) * K_jet ^ 2 + 2 * B * K_jet ^ 2) * ‖u_k - u‖ ^ 2 := by
      dsimp [K, M]
      rw [max_le_iff]
      refine ⟨?_, ?_⟩
      · have h1 : 2 * (B * K_jet ^ 2 / 2 * ‖u_k - u‖ ^ 2) =
            (B * K_jet ^ 2) * ‖u_k - u‖ ^ 2 := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    calc M + K ≤ (B * K_jet ^ 2 / 2) * ‖u_k - u‖ ^ 2 +
          max (B * K_jet ^ 2) (2 * B * (1 + R) * K_jet ^ 2 + 2 * B * K_jet ^ 2) *
            ‖u_k - u‖ ^ 2 := add_le_add (le_refl M) hK_le
      _ = C_Q * ‖u_k - u‖ ^ 2 := by dsimp [C_Q]; ring

end RemainderEstimate

section Theorem51

/-- **Theorem 5.1 (`thm:main3`, `GGKTZ_revised.tex:1252-1300`) — Local quadratic convergence for
fully nonlinear uniformly parabolic equations**:
Under `AssumpFN F lam Lam`, for any classical solution `u ∈ X_T` of Eq. `(5.1)`, there exist
`C_* > 0` and `δ₀ > 0` such that if `δ := ‖u⁰ - u‖_{X_T} ≤ δ₀`, then the Newton iterates
`u^k := fnNewtonSeq hα₀ hα₁ hF g u⁰ k` satisfy
`‖u^{k+1} - u‖_{X_T} ≤ C_* ‖u^k - u‖_{X_T}^2` and
`‖u^k - u‖_{X_T} ≤ C_*⁻¹ (C_* δ)^{2^k}` for all `k ≥ 0`. -/
theorem theorem_5_1_fully_nonlinear_local_quadratic
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    {g : InitSpace n α} {u : XT n hT α} (hu : IsClassicalFNSol F g u) :
    ∃ (C_star δ₀ : ℝ), 0 < C_star ∧ 0 < δ₀ ∧
      ∀ (u0 : XT n hT α),
        let δ := ‖u0 - u‖
        δ ≤ δ₀ →
        ∀ k : ℕ,
          let uk := fnNewtonSeq hα₀ hα₁ hF g u0 k
          ‖fnNewtonSeq hα₀ hα₁ hF g u0 (k + 1) - u‖ ≤ C_star * ‖uk - u‖ ^ 2 ∧
          ‖uk - u‖ ≤ C_star⁻¹ * (C_star * δ) ^ (2 ^ k) := by
  obtain ⟨C_Q, M_coeff, hCQ0, hM0, hrem⟩ :=
    exists_fn_quadratic_remainder_bound hT hα₀ hα₁ hF hu
  obtain ⟨C_par, hCpar0, hpar⟩ :=
    exists_norm_euclideanCauchyDataCLE_symm_le (ι := Fin n) hα₀ hα₁ hF.lam_pos Lam hM0 hT.le
  let C_star : ℝ := max 1 (C_par * C_Q)
  have hCstar_ge_one : 1 ≤ C_star := le_max_left _ _
  have hCstar_pos : 0 < C_star := zero_lt_one.trans_le hCstar_ge_one
  let δ₀ : ℝ := min 1 (1 / (2 * C_star))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (by positivity)
  have hδ₀_le_one : δ₀ ≤ 1 := min_le_left _ _
  refine ⟨C_star, δ₀, hCstar_pos, hδ₀_pos, fun u0 hδ k ↦ ?_⟩
  have hstep : ∀ v : XT n hT α, ‖v - u‖ ≤ 1 →
      ‖fnNewtonStep hα₀ hα₁ hF g v - u‖ ≤ C_star * ‖v - u‖ ^ 2 := by
    intro v hv1
    obtain ⟨hdiff_bd, hdrift_bd, Q_k, hQ_pt, hQ_norm⟩ := hrem v hv1
    have hpde : euclideanParabolicOperatorL (ι := Fin n) hα₁.le
        (fnDiffCoeff hα₁.le hF v) (fnDriftCoeff hα₁.le hF v) 0
        (fnNewtonStep hα₀ hα₁ hF g v - u) = Q_k := by
      ext p
      rw [← fnLinOp_def hα₁.le hF v, map_sub, HolderSpace.sub_apply,
        fnNewtonStep_pde, fnEllRhs_apply, fnLinOp_apply, hQ_pt p, inner_sub_right]
      rw [← SymMat.inner_eq_frobInner (gradXF F (slabSpace p) (gradVec v p) (hessSymMat v p))
          (hessSymMat u p - hessSymMat v p),
        inner_sub_right, SymMat.inner_eq_frobInner, SymMat.inner_eq_frobInner]
      have hu_pde := hu.pde p
      linarith only [hu_pde]
    have hinit :
        (fnNewtonStep hα₀ hα₁ hF g v - u).spatialTrace ⟨0, left_mem_Icc.2 hT.le⟩ = 0 := by
      simp [spatialTrace_sub, ← initTime_eq hT, fnNewtonStep_init, hu.init]
    have heq_symm := (euclideanCauchyDataCLE_symm_eq_iff hT hα₀ hα₁
      (fnDiffCoeff hα₁.le hF v) (fnDriftCoeff hα₁.le hF v) 0 hF.lam_pos
      (fun p ξ ↦ (fnDiffCoeff_quadForm_bounds hα₁.le hF v p ξ).1)
      Q_k 0 (fnNewtonStep hα₀ hα₁ hF g v - u)).mpr ⟨hpde, hinit⟩
    have hbd := (hpar hT (by linarith : T - 0 ≤ T)
      (fnDiffCoeff hα₁.le hF v) (fnDriftCoeff hα₁.le hF v) 0
      (fun p ξ ↦ (fnDiffCoeff_quadForm_bounds hα₁.le hF v p ξ).1)
      (fun p ξ ↦ (fnDiffCoeff_quadForm_bounds hα₁.le hF v p ξ).2)
      hdiff_bd hdrift_bd (by simp [hM0])).1 Q_k 0
    simp only [norm_zero, add_zero] at hbd
    rw [← heq_symm]
    calc ‖(euclideanCauchyDataCLE hT hα₀ hα₁
          (fnDiffCoeff hα₁.le hF v) (fnDriftCoeff hα₁.le hF v) 0 hF.lam_pos
          (fun p ξ ↦ (fnDiffCoeff_quadForm_bounds hα₁.le hF v p ξ).1)).symm (Q_k, 0)‖
        ≤ C_par * ‖Q_k‖ := hbd
      _ ≤ C_par * (C_Q * ‖v - u‖ ^ 2) := mul_le_mul_of_nonneg_left hQ_norm hCpar0.le
      _ = (C_par * C_Q) * ‖v - u‖ ^ 2 := by ring
      _ ≤ C_star * ‖v - u‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hmain : ∀ m : ℕ,
      ‖fnNewtonSeq hα₀ hα₁ hF g u0 m - u‖ ≤ δ₀ ∧
      ‖fnNewtonSeq hα₀ hα₁ hF g u0 m - u‖ ≤ C_star⁻¹ * (C_star * ‖u0 - u‖) ^ (2 ^ m) := by
    intro m
    induction m with
    | zero =>
      simp only [fnNewtonSeq_zero, pow_zero, pow_one]
      refine ⟨hδ, le_of_eq ?_⟩
      field_simp [ne_of_gt hCstar_pos]
    | succ m ihm =>
      rw [fnNewtonSeq_succ]
      have hquad := hstep (fnNewtonSeq hα₀ hα₁ hF g u0 m) (ihm.1.trans hδ₀_le_one)
      have hCδ : C_star * ‖fnNewtonSeq hα₀ hα₁ hF g u0 m - u‖ ≤
          (C_star * ‖u0 - u‖) ^ (2 ^ m) := by
        have h := mul_le_mul_of_nonneg_left ihm.2 hCstar_pos.le
        simpa [mul_inv_cancel_left₀ (ne_of_gt hCstar_pos)] using h
      have hle_exp : ‖fnNewtonStep hα₀ hα₁ hF g (fnNewtonSeq hα₀ hα₁ hF g u0 m) - u‖ ≤
          C_star⁻¹ * (C_star * ‖u0 - u‖) ^ (2 ^ (m + 1)) := by
        calc ‖fnNewtonStep hα₀ hα₁ hF g (fnNewtonSeq hα₀ hα₁ hF g u0 m) - u‖
            ≤ C_star * ‖fnNewtonSeq hα₀ hα₁ hF g u0 m - u‖ ^ 2 := hquad
          _ = C_star⁻¹ * (C_star * ‖fnNewtonSeq hα₀ hα₁ hF g u0 m - u‖) ^ 2 := by
              field_simp [ne_of_gt hCstar_pos]
          _ ≤ C_star⁻¹ * ((C_star * ‖u0 - u‖) ^ (2 ^ m)) ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hCstar_pos.le)
              exact pow_le_pow_left₀ (mul_nonneg hCstar_pos.le (norm_nonneg _)) hCδ 2
          _ = C_star⁻¹ * (C_star * ‖u0 - u‖) ^ (2 ^ (m + 1)) := by
              rw [← pow_mul, pow_succ]
      have hle_δ0 : ‖fnNewtonStep hα₀ hα₁ hF g (fnNewtonSeq hα₀ hα₁ hF g u0 m) - u‖ ≤ δ₀ := by
        calc ‖fnNewtonStep hα₀ hα₁ hF g (fnNewtonSeq hα₀ hα₁ hF g u0 m) - u‖
            ≤ C_star * ‖fnNewtonSeq hα₀ hα₁ hF g u0 m - u‖ ^ 2 := hquad
          _ = (C_star * ‖fnNewtonSeq hα₀ hα₁ hF g u0 m - u‖) *
                ‖fnNewtonSeq hα₀ hα₁ hF g u0 m - u‖ := by ring
          _ ≤ (C_star * δ₀) * δ₀ :=
              mul_le_mul (mul_le_mul_of_nonneg_left ihm.1 hCstar_pos.le) ihm.1
                (norm_nonneg _) (mul_nonneg hCstar_pos.le hδ₀_pos.le)
          _ ≤ (1 / 2) * δ₀ := by
              refine mul_le_mul_of_nonneg_right ?_ hδ₀_pos.le
              calc C_star * δ₀ ≤ C_star * (1 / (2 * C_star)) :=
                    mul_le_mul_of_nonneg_left (min_le_right _ _) hCstar_pos.le
                _ = 1 / 2 := by field_simp [ne_of_gt hCstar_pos]
          _ ≤ 1 * δ₀ := by linarith only [hδ₀_pos]
          _ = δ₀ := one_mul _
      exact ⟨hle_δ0, hle_exp⟩
  have hk_step := hstep (fnNewtonSeq hα₀ hα₁ hF g u0 k) ((hmain k).1.trans hδ₀_le_one)
  have hk_exp := (hmain k).2
  refine ⟨?_, hk_exp⟩
  rw [fnNewtonSeq_succ]
  exact hk_step

/-- Paper `C_b^{2+α,1+α/2}` norm version (`paperXTNorm`, Section 2.1) of Theorem 5.1. -/
theorem theorem_5_1_fully_nonlinear_local_quadratic_paperNorm
    {n : ℕ} {T : ℝ} (hT : 0 < T) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {F : Euc n → Euc n → SymMat n → ℝ} {lam Lam : ℝ} (hF : AssumpFN F lam Lam)
    {g : InitSpace n α} {u : XT n hT α} (hu : IsClassicalFNSol F g u) :
    ∃ (C_paper δ_paper : ℝ), 0 < C_paper ∧ 0 < δ_paper ∧
      ∀ (u0 : XT n hT α),
        paperXTNorm (u0 - u) ≤ δ_paper →
        ∀ k : ℕ,
          let uk := fnNewtonSeq hα₀ hα₁ hF g u0 k
          paperXTNorm (fnNewtonSeq hα₀ hα₁ hF g u0 (k + 1) - u) ≤
            C_paper * (paperXTNorm (uk - u)) ^ 2 ∧
          paperXTNorm (uk - u) ≤ C_paper⁻¹ * (C_paper * paperXTNorm (u0 - u)) ^ (2 ^ k) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, heq⟩ := paperXTNorm_equiv_norm hT α
  obtain ⟨C_star, δ₀, hCstar, hδ₀, hthm⟩ :=
    theorem_5_1_fully_nonlinear_local_quadratic hT hα₀ hα₁ hF hu
  let C_paper : ℝ := C_star * c₂ / c₁ ^ 2
  have hCpaper : 0 < C_paper := by positivity
  let δ_paper : ℝ := c₁ * δ₀
  have hδpaper : 0 < δ_paper := by positivity
  have hpaper_nn : ∀ v : XT n hT α, 0 ≤ paperXTNorm v := fun v ↦
    (mul_nonneg hc₁.le (norm_nonneg v)).trans (heq v).1
  refine ⟨C_paper, δ_paper, hCpaper, hδpaper, fun u0 hu0 k ↦ ?_⟩
  have hnorm0 : ‖u0 - u‖ ≤ δ₀ := by
    have h1 := (heq (u0 - u)).1
    nlinarith only [h1, hu0, hc₁]
  have hquad_fn : ∀ m : ℕ,
      paperXTNorm (fnNewtonSeq hα₀ hα₁ hF g u0 (m + 1) - u) ≤
        C_paper * (paperXTNorm (fnNewtonSeq hα₀ hα₁ hF g u0 m - u)) ^ 2 := by
    intro m
    have hxt := hthm u0 hnorm0 m
    have hk1 := (heq (fnNewtonSeq hα₀ hα₁ hF g u0 (m + 1) - u)).2
    have hk := (heq (fnNewtonSeq hα₀ hα₁ hF g u0 m - u)).1
    calc paperXTNorm (fnNewtonSeq hα₀ hα₁ hF g u0 (m + 1) - u)
        ≤ c₂ * ‖fnNewtonSeq hα₀ hα₁ hF g u0 (m + 1) - u‖ := hk1
      _ ≤ c₂ * (C_star * ‖fnNewtonSeq hα₀ hα₁ hF g u0 m - u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hxt.1 hc₂.le
      _ ≤ c₂ * (C_star * (paperXTNorm (fnNewtonSeq hα₀ hα₁ hF g u0 m - u) / c₁) ^ 2) := by
          gcongr
          rw [le_div_iff₀ hc₁]
          simpa [mul_comm] using hk
      _ = C_paper * (paperXTNorm (fnNewtonSeq hα₀ hα₁ hF g u0 m - u)) ^ 2 := by
          dsimp [C_paper]
          ring
  have hexp_fn : ∀ m : ℕ,
      paperXTNorm (fnNewtonSeq hα₀ hα₁ hF g u0 m - u) ≤
        C_paper⁻¹ * (C_paper * paperXTNorm (u0 - u)) ^ (2 ^ m) := by
    intro m
    induction m with
    | zero =>
      simp only [fnNewtonSeq_zero, pow_zero, pow_one]
      exact le_of_eq (by field_simp [ne_of_gt hCpaper])
    | succ m ihm =>
      have hC_nn : 0 ≤ C_paper * paperXTNorm (fnNewtonSeq hα₀ hα₁ hF g u0 m - u) :=
        mul_nonneg hCpaper.le (hpaper_nn _)
      have hmul : C_paper * paperXTNorm (fnNewtonSeq hα₀ hα₁ hF g u0 m - u) ≤
          (C_paper * paperXTNorm (u0 - u)) ^ (2 ^ m) := by
        have h := mul_le_mul_of_nonneg_left ihm hCpaper.le
        simpa [mul_inv_cancel_left₀ (ne_of_gt hCpaper)] using h
      calc paperXTNorm (fnNewtonSeq hα₀ hα₁ hF g u0 (m + 1) - u)
          ≤ C_paper * (paperXTNorm (fnNewtonSeq hα₀ hα₁ hF g u0 m - u)) ^ 2 := hquad_fn m
        _ = C_paper⁻¹ * (C_paper * paperXTNorm (fnNewtonSeq hα₀ hα₁ hF g u0 m - u)) ^ 2 := by
            field_simp [ne_of_gt hCpaper]
        _ ≤ C_paper⁻¹ * ((C_paper * paperXTNorm (u0 - u)) ^ (2 ^ m)) ^ 2 := by gcongr
        _ = C_paper⁻¹ * (C_paper * paperXTNorm (u0 - u)) ^ (2 ^ (m + 1)) := by
            rw [← pow_mul, pow_succ]
  exact ⟨hquad_fn k, hexp_fn k⟩

end Theorem51

section WitnessSection5

/-- Non-degenerate Section 5 nonlinear operator
`F(x, p, X) = (1 - √(1 + p₀²)) - X₀₀ - (1/4) sin(X₀₀)` for `n = 1`. -/
def witnessFN : Euc 1 → Euc 1 → SymMat 1 → ℝ :=
  fun _ p X ↦
    (1 - √(1 + (p 0) ^ 2)) - SymMat.entry X 0 0 - (1 / 4 : ℝ) * Real.sin (SymMat.entry X 0 0)

private lemma witnessFN_contDiff : ContDiff ℝ 3 (fnFlat witnessFN) := by
  let projP : (Euc 1 × Euc 1 × SymMat 1) →L[ℝ] ℝ :=
    { toFun := fun q ↦ q.2.1 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (continuous_fst.comp continuous_snd) }
  let projX : (Euc 1 × Euc 1 × SymMat 1) →L[ℝ] ℝ :=
    (symMatEntryL 1 0 0).comp ((ContinuousLinearMap.snd ℝ (Euc 1) (SymMat 1)).comp
      (ContinuousLinearMap.snd ℝ (Euc 1) (Euc 1 × SymMat 1)))
  have h1 : ContDiff ℝ 3 (fun q : Euc 1 × Euc 1 × SymMat 1 ↦ 1 + (projP q) ^ 2) :=
    contDiff_const.add ((projP.contDiff).pow 2)
  have hsqrt : ContDiff ℝ 3 (fun q : Euc 1 × Euc 1 × SymMat 1 ↦ √(1 + (projP q) ^ 2)) :=
    h1.sqrt fun q ↦ by positivity
  have heq : fnFlat witnessFN = fun q : Euc 1 × Euc 1 × SymMat 1 ↦
      (1 - √(1 + (projP q) ^ 2)) - projX q - (1 / 4 : ℝ) * Real.sin (projX q) := by
    funext q
    rw [fnFlat_def, witnessFN]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      symMatEntryL_apply, projX]
    rfl
  rw [heq]
  exact ((contDiff_const.sub hsqrt).sub projX.contDiff).sub
    (contDiff_const.mul (Real.contDiff_sin.comp projX.contDiff))

private lemma fderiv_shift_invariant_fst
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : Euc 1 × Euc 1 × SymMat 1 → W) (hG : Differentiable ℝ G)
    (hinv : ∀ (x y : Euc 1) (p : Euc 1) (X : SymMat 1), G (x, p, X) = G (y, p, X))
    (x p : Euc 1) (X : SymMat 1) :
    fderiv ℝ G (x, p, X) = fderiv ℝ G (0, p, X) := by
  have hcomp_fun : G ∘ (fun q : Euc 1 × Euc 1 × SymMat 1 ↦ (q.1 + x, q.2)) = G := by
    funext q
    exact hinv (q.1 + x) q.1 q.2.1 q.2.2
  have hshift_deriv :
      HasFDerivAt (fun q : Euc 1 × Euc 1 × SymMat 1 ↦ (q.1 + x, q.2))
        (ContinuousLinearMap.id ℝ (Euc 1 × Euc 1 × SymMat 1)) (0, p, X) := by
    have hf1 : HasFDerivAt (fun q : Euc 1 × Euc 1 × SymMat 1 ↦ q.1 + x)
        (ContinuousLinearMap.fst ℝ (Euc 1) (Euc 1 × SymMat 1)) (0, p, X) :=
      (ContinuousLinearMap.fst ℝ (Euc 1) (Euc 1 × SymMat 1)).hasFDerivAt.add_const x
    have hf2 : HasFDerivAt (fun q : Euc 1 × Euc 1 × SymMat 1 ↦ q.2)
        (ContinuousLinearMap.snd ℝ (Euc 1) (Euc 1 × SymMat 1)) (0, p, X) :=
      (ContinuousLinearMap.snd ℝ (Euc 1) (Euc 1 × SymMat 1)).hasFDerivAt
    convert hf1.prodMk hf2 using 1
    ext q <;> rfl
  have hder : HasFDerivAt (G ∘ (fun q : Euc 1 × Euc 1 × SymMat 1 ↦ (q.1 + x, q.2)))
      (fderiv ℝ G (x, p, X)) (0, p, X) := by
    have heq_pt : ((0 : Euc 1) + x, (p, X)) = (x, p, X) := by rw [zero_add]
    have hG0 := (hG (x, p, X)).hasFDerivAt
    rw [← heq_pt] at hG0
    simpa [ContinuousLinearMap.comp_id] using hG0.comp (0, p, X) hshift_deriv
  rw [hcomp_fun] at hder
  exact hder.fderiv.symm

private lemma shift_inv_compact_bound
    {E : Type} [NormedAddCommGroup E]
    {G : Euc 1 × Euc 1 × SymMat 1 → E} (hG_cont : Continuous G)
    (hG_inv : ∀ (x y : Euc 1) (p : Euc 1) (X : SymMat 1), G (x, p, X) = G (y, p, X))
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x p : Euc 1) (X : SymMat 1), ‖p‖ < R → ‖X‖ < R → ‖G (x, p, X)‖ ≤ C := by
  have hK_cpt : IsCompact (Metric.closedBall (0 : Euc 1) R ×ˢ
      Metric.closedBall (0 : SymMat 1) R) :=
    (isCompact_closedBall (0 : Euc 1) R).prod (isCompact_closedBall (0 : SymMat 1) R)
  have hnorm_cd : Continuous (fun z : Euc 1 × SymMat 1 ↦ ‖G (0, z)‖) :=
    (hG_cont.comp (continuous_const.prodMk continuous_id)).norm
  obtain ⟨C, hC⟩ := hK_cpt.exists_bound_of_continuousOn hnorm_cd.continuousOn
  have hz0 : ((0 : Euc 1), (0 : SymMat 1)) ∈
      Metric.closedBall (0 : Euc 1) R ×ˢ Metric.closedBall (0 : SymMat 1) R :=
    ⟨Metric.mem_closedBall_self hR.le, Metric.mem_closedBall_self hR.le⟩
  have hC0 : 0 ≤ C :=
    (norm_nonneg _).trans ((Real.norm_of_nonneg (norm_nonneg _)).symm.trans_le (hC _ hz0))
  refine ⟨C, hC0, fun x p X hp hX ↦ ?_⟩
  have hz_mem : (p, X) ∈
      Metric.closedBall (0 : Euc 1) R ×ˢ Metric.closedBall (0 : SymMat 1) R :=
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hp.le,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hX.le⟩
  calc ‖G (x, p, X)‖ = ‖G (0, p, X)‖ := by rw [hG_inv x 0 p X]
    _ ≤ C := (Real.norm_of_nonneg (norm_nonneg _)).symm.trans_le (hC (p, X) hz_mem)

private lemma witnessFN_bounded_jets :
    ∀ R : ℝ, 0 < R → ∃ C : ℝ, C ≥ 0 ∧ ∀ (x p : Euc 1) (X : SymMat 1),
      ‖p‖ < R → ‖X‖ < R →
        |witnessFN x p X| ≤ C ∧
        ‖fderiv ℝ (fnFlat witnessFN) (x, p, X)‖ ≤ C ∧
        ‖gradPF witnessFN x p X‖ ≤ C ∧
        ‖fderiv ℝ (fun q ↦ gradPF witnessFN q.1 q.2.1 q.2.2) (x, p, X)‖ ≤ C ∧
        ‖gradXF witnessFN x p X‖ ≤ C ∧
        ‖fderiv ℝ (fun q ↦ gradXF witnessFN q.1 q.2.1 q.2.2) (x, p, X)‖ ≤ C ∧
        ‖hessJetF witnessFN x p X‖ ≤ C ∧
        ‖fderiv ℝ (fun q ↦ hessJetF witnessFN q.1 q.2.1 q.2.2) (x, p, X)‖ ≤ C := by
  intro R hR
  have hs := witnessFN_contDiff
  have h0_inv : ∀ x y p X, fnFlat witnessFN (x, p, X) = fnFlat witnessFN (y, p, X) :=
    fun _ _ _ _ ↦ by rw [fnFlat_def, fnFlat_def]; rfl
  have hgp_inv : ∀ x y p X,
      gradPF witnessFN x p X = gradPF witnessFN y p X := fun x y p X ↦ by
    rw [gradPF_def, gradPF_def]; rfl
  have hgx_inv : ∀ x y p X,
      gradXF witnessFN x p X = gradXF witnessFN y p X := fun x y p X ↦ by
    rw [gradXF_def, gradXF_def]; rfl
  have hhj_inv : ∀ x y p X,
      hessJetF witnessFN x p X = hessJetF witnessFN y p X := fun x y p X ↦ by
    rw [hessJetF_def, hessJetF_def]; rfl
  obtain ⟨C0, hC0, b0⟩ := shift_inv_compact_bound (hs.continuous) h0_inv hR
  obtain ⟨C1, hC1, b1⟩ := shift_inv_compact_bound (hs.continuous_fderiv (by norm_num))
    (fun x y p X ↦ by rw [fderiv_shift_invariant_fst _ (hs.differentiable (by norm_num)) h0_inv x,
      fderiv_shift_invariant_fst _ (hs.differentiable (by norm_num)) h0_inv y]) hR
  obtain ⟨C2, hC2, b2⟩ := shift_inv_compact_bound (contDiff_gradPF hs).continuous hgp_inv hR
  obtain ⟨C3, hC3, b3⟩ := shift_inv_compact_bound
    ((contDiff_gradPF hs).continuous_fderiv (by norm_num))
    (fun x y p X ↦ by
      have hd := (contDiff_gradPF hs).differentiable (by norm_num)
      rw [fderiv_shift_invariant_fst _ hd hgp_inv x, fderiv_shift_invariant_fst _ hd hgp_inv y]) hR
  obtain ⟨C4, hC4, b4⟩ := shift_inv_compact_bound (contDiff_gradXF hs).continuous hgx_inv hR
  obtain ⟨C5, hC5, b5⟩ := shift_inv_compact_bound
    ((contDiff_gradXF hs).continuous_fderiv (by norm_num))
    (fun x y p X ↦ by
      have hd := (contDiff_gradXF hs).differentiable (by norm_num)
      rw [fderiv_shift_invariant_fst _ hd hgx_inv x, fderiv_shift_invariant_fst _ hd hgx_inv y]) hR
  obtain ⟨C6, hC6, b6⟩ := shift_inv_compact_bound (contDiff_hessJetF hs).continuous hhj_inv hR
  obtain ⟨C7, hC7, b7⟩ := shift_inv_compact_bound
    ((contDiff_hessJetF hs).continuous_fderiv (by norm_num))
    (fun x y p X ↦ by
      have hd := (contDiff_hessJetF hs).differentiable (by norm_num)
      rw [fderiv_shift_invariant_fst _ hd hhj_inv x, fderiv_shift_invariant_fst _ hd hhj_inv y]) hR
  let C : ℝ := max (max (max C0 C1) (max C2 C3)) (max (max C4 C5) (max C6 C7))
  have hC : 0 ≤ C := hC0.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨C, hC, fun x p X hp hX ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : |witnessFN x p X| ≤ C0 := by simpa [fnFlat_def] using b0 x p X hp hX
    exact h.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · exact (b1 x p X hp hX).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · exact (b2 x p X hp hX).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · exact (b3 x p X hp hX).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · exact (b4 x p X hp hX).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (b5 x p X hp hX).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (b6 x p X hp hX).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (b7 x p X hp hX).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

private lemma witnessFN_elliptic :
    ∀ (x p : Euc 1) (X Y : SymMat 1), SymMat.isPosSemidef Y →
      -(5 / 4 : ℝ) * SymMat.tr Y ≤ witnessFN x p (X + Y) - witnessFN x p X ∧
      witnessFN x p (X + Y) - witnessFN x p X ≤ -(3 / 4 : ℝ) * SymMat.tr Y := by
  intro x p X Y hY
  have hy0 : 0 ≤ SymMat.entry Y 0 0 := by
    have hξ := (SymMat.isPosSemidef_iff Y).mp hY (EuclideanSpace.single 0 1)
    have hs : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
    simp only [Fin.sum_univ_one] at hξ
    rw [hs, mul_one, mul_one] at hξ
    exact hξ
  have htr : SymMat.tr Y = SymMat.entry Y 0 0 := by
    rw [SymMat.tr_def, Fin.sum_univ_one]
  have hdiff_F :
      witnessFN x p (X + Y) - witnessFN x p X =
        -SymMat.entry Y 0 0 -
          (1 / 4 : ℝ) * (Real.sin (SymMat.entry X 0 0 + SymMat.entry Y 0 0) -
            Real.sin (SymMat.entry X 0 0)) := by
    simp only [witnessFN, SymMat.entry_add]
    ring
  have hsin :
      |Real.sin (SymMat.entry X 0 0 + SymMat.entry Y 0 0) - Real.sin (SymMat.entry X 0 0)| ≤
        SymMat.entry Y 0 0 :=
    (Real.abs_sin_sub_sin_le (SymMat.entry X 0 0 + SymMat.entry Y 0 0)
      (SymMat.entry X 0 0)).trans_eq (by rw [add_sub_cancel_left, abs_of_nonneg hy0])
  have hsin_le := abs_le.mp hsin
  rw [htr, hdiff_F]
  exact ⟨by linarith only [hsin_le.1, hsin_le.2, hy0],
    by linarith only [hsin_le.1, hsin_le.2, hy0]⟩

/-- Verification of `AssumpFN` (`(5.2)`–`(5.3)`) for `witnessFN` with `lam = 3/4, Lam = 5/4`. -/
lemma witnessFN_assumpFN : AssumpFN witnessFN (3 / 4) (5 / 4) :=
  ⟨by norm_num, by norm_num, witnessFN_contDiff, witnessFN_bounded_jets, witnessFN_elliptic⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Section 5 (Theorem 5.1):
satisfies `AssumpFN witnessFN (3/4) (5/4)`, `IsClassicalFNSol witnessFN g u`, `u0 ≠ u`
with `u0.spatialTrace (initTime zero_lt_one) = g`, and the full Theorem 5.1 quadratic convergence
conclusion. -/
theorem witness_section_5 :
    ∃ (hα₀ : (0 : ℝ≥0) < 1 / 2) (hα₁ : (1 / 2 : ℝ≥0) < 1)
      (u : XT 1 zero_lt_one (1 / 2 : ℝ≥0))
      (g : InitSpace 1 (1 / 2 : ℝ≥0))
      (u0 : XT 1 zero_lt_one (1 / 2 : ℝ≥0))
      (C_star δ₀ : ℝ),
      AssumpFN witnessFN (3 / 4) (5 / 4) ∧
      IsClassicalFNSol witnessFN g u ∧
      0 < C_star ∧ 0 < δ₀ ∧
      u0.spatialTrace (initTime zero_lt_one) = g ∧
      u0 ≠ u ∧
      ‖u0 - u‖ ≤ δ₀ ∧
      ∀ k : ℕ,
        let uk := fnNewtonSeq hα₀ hα₁ witnessFN_assumpFN g u0 k
        ‖fnNewtonSeq hα₀ hα₁ witnessFN_assumpFN g u0 (k + 1) - u‖ ≤ C_star * ‖uk - u‖ ^ 2 ∧
        ‖uk - u‖ ≤ C_star⁻¹ * (C_star * ‖u0 - u‖) ^ (2 ^ k) := by
  have hα₀ : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hα₁ : (1 / 2 : ℝ≥0) < 1 := by norm_num
  let u : XT 1 zero_lt_one (1 / 2 : ℝ≥0) :=
    ParabolicC2HolderSpace.const (α := (1 / 2 : ℝ≥0)) (E := Euc 1) (hab := zero_lt_one) (1 : ℝ)
  let g : InitSpace 1 (1 / 2 : ℝ≥0) := u.spatialTrace (initTime zero_lt_one)
  have hu_sol : IsClassicalFNSol witnessFN g u := by
    refine ⟨rfl, fun p ↦ ?_⟩
    have hgv : gradVec u p = 0 := by
      ext i
      simp [u, gradVec_apply]
    have hhs : hessSymMat u p = 0 := by
      refine SymMat.ext_entry fun i j ↦ ?_
      simp [u, hessSymMat_entry]
    have htd : timeDerivL u p = 0 := by
      simp [u]
    rw [htd, hgv, hhs]
    simp [witnessFN]
  obtain ⟨C_star, δ₀, hCstar, hδ₀, hthm⟩ :=
    theorem_5_1_fully_nonlinear_local_quadratic zero_lt_one hα₀ hα₁ witnessFN_assumpFN hu_sol
  let lt : XT 1 zero_lt_one (1 / 2 : ℝ≥0) := linearTime zero_lt_one
  let ε : ℝ := δ₀ / (‖lt‖ + 1)
  have hε_pos : 0 < ε := by positivity
  let u0 : XT 1 zero_lt_one (1 / 2 : ℝ≥0) := u + ε • lt
  have hu0_init : u0.spatialTrace (initTime zero_lt_one) = g := by
    dsimp only [u0]
    rw [spatialTrace_add, spatialTrace_smul]
    have hlt0 : lt.spatialTrace (initTime zero_lt_one) = 0 := by
      ext x
      rw [initTime_eq zero_lt_one, spatialTrace_apply, linearTime_apply, time_slabMk]
      simp
    simp [g, hlt0]
  have hu0_ne : u0 ≠ u := by
    intro heq
    have hsub : u0 - u = 0 := sub_eq_zero.mpr heq
    let pt : Slab 1 1 := slabMk (0 : Euc 1) ⟨1, right_mem_Icc.2 zero_lt_one.le⟩
    have hval := congrArg (fun f : XT 1 zero_lt_one (1 / 2 : ℝ≥0) ↦ f pt) hsub
    have hlt_pt : lt pt = 1 := by
      simp [lt, pt, linearTime_apply]
    have hε_eq : (u0 - u) pt = ε := by
      have : u0 - u = ε • lt := by simp [u0]
      rw [this, ParabolicC2HolderSpace.smul_apply, smul_eq_mul, hlt_pt, mul_one]
    rw [hε_eq, ParabolicC2HolderSpace.zero_apply] at hval
    linarith only [hε_pos, hval]
  have hu0_dist : ‖u0 - u‖ ≤ δ₀ := by
    have hsub : u0 - u = ε • lt := by simp [u0]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε_pos.le]
    have hlt_le : ‖lt‖ ≤ ‖lt‖ + 1 := le_add_of_nonneg_right zero_le_one
    calc ε * ‖lt‖ = δ₀ * (‖lt‖ / (‖lt‖ + 1)) := by dsimp [ε]; ring
      _ ≤ δ₀ * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity : 0 < ‖lt‖ + 1)).mpr hlt_le) hδ₀.le
      _ = δ₀ := mul_one _
  exact ⟨hα₀, hα₁, u, g, u0, C_star, δ₀, witnessFN_assumpFN, hu_sol, hCstar, hδ₀,
    hu0_init, hu0_ne, hu0_dist, fun k ↦ hthm u0 hu0_dist k⟩

end WitnessSection5

end Papers.arxiv_2611_15678
