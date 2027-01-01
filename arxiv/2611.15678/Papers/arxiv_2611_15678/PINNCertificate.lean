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

public import Papers.arxiv_2611_15678.TorusEnergy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 7: PINN Residual Certificates for Inexact Newton Steps

This file formalizes Section 7 (`sec:pinn-certificate`, `GGKTZ_revised.tex:2588-3020`):
- Nonlinear PDE residual `pinnResidual` (Eq. `(7.2)`), Hamiltonian derivative bounds
  `PinnHamBound` (Eq. `(7.3)`), linearized residual `pinnLinearResidual` (Eq. `(7.8)`),
  quadratic remainder `pinnQuadRemainder` (Eq. `(7.15)`), and certificate `pinnCertificate`
  (Eq. `(7.18)`).
- Lemma 7.1 (`lemma_7_1_pinn_linear_energy`, `lem:pinn-linear-energy`).
- Lemma 7.2 (`lemma_7_2_pinn_nonlinear_stability`, `lem:pinn-nonlinear-stability`).
- Lemma 7.3 (`lemma_7_3_pinn_residual_identity`, `lem:pinn-residual-identity`).
- Theorem 7.4 (`theorem_7_4_pinn_aposteriori`, `thm:pinn-aposteriori`).
- L⁴ remark (`slabL2Norm_gradSq_eq_L4_sq`), calibration ratio bound (`pinn_calibration_ratio_le`),
  and unconditional non-degenerate witness (`witness_section_7`).
-/

public section

noncomputable section

namespace Papers.arxiv_2611_15678

open Set Metric MeasureTheory Filter
open scoped NNReal Real InnerProductSpace BigOperators

section Definitions

/-- Viscous Hamilton--Jacobi operator `f[v] := v_t + H(x, Dv) - Δv`, Eq. `(7.2)`. -/
def pinnResidual {n : ℕ} (H : Euc n → Euc n → ℝ) (v : Euc n → ℝ → ℝ)
    (x : Euc n) (t : ℝ) : ℝ :=
  timeDerivAt v x t + H x (spatialGrad v x t) - spatialLapl v x t

/-- Global bounded-derivative hypotheses on the modified Hamiltonian `H` in Eq. `(7.3)`
(`GGKTZ_revised.tex:2617-2626`): `H ∈ C^2_p` globally, continuous in `(x, p)` together with `D_p H`,
`‖D_p H‖_{L^∞} ≤ M₁`, and `sup ‖D²_{pp} H‖_{op} ≤ M₂`. -/
structure PinnHamBound {n : ℕ} (H : Euc n → Euc n → ℝ) (M₁ M₂ : ℝ) : Prop where
  M₁_nonneg : 0 ≤ M₁
  M₂_nonneg : 0 ≤ M₂
  smooth_p : ∀ x : Euc n, ContDiff ℝ 2 (H x)
  cont : Continuous (fun q : Euc n × Euc n ↦ H q.1 q.2)
  cont_gradP : Continuous (fun q : Euc n × Euc n ↦ gradP H q.1 q.2)
  gradP_bound : ∀ x p : Euc n, ‖gradP H x p‖ ≤ M₁
  hessPP_bound : ∀ x p : Euc n, ‖hessPP H x p‖ ≤ M₂

/-- Explicit energy stability constant
`C(T, B) := √(exp((1 + B²) T) + 1 + (1 + B²) T exp((1 + B²) T))` from Lemma 7.1. -/
def pinnEnergyConst (T B : ℝ) : ℝ :=
  Real.sqrt (Real.exp ((1 + B ^ 2) * T) + 1 + (1 + B ^ 2) * T * Real.exp ((1 + B ^ 2) * T))

lemma pinnEnergyConst_pos {T : ℝ} (hT : 0 ≤ T) (B : ℝ) : 0 < pinnEnergyConst T B := by
  dsimp only [pinnEnergyConst]
  have h1 : 0 < Real.exp ((1 + B ^ 2) * T) := Real.exp_pos _
  have h2 : 0 ≤ (1 + B ^ 2) * T * Real.exp ((1 + B ^ 2) * T) := by positivity
  exact Real.sqrt_pos.mpr (by linarith only [h1, h2])

lemma pinnEnergyConst_nonneg (T B : ℝ) : 0 ≤ pinnEnergyConst T B :=
  Real.sqrt_nonneg _

lemma pinnEnergyConst_mono {T B₁ B₂ : ℝ} (hT : 0 ≤ T) (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) :
    pinnEnergyConst T B₁ ≤ pinnEnergyConst T B₂ := by
  dsimp only [pinnEnergyConst]
  refine Real.sqrt_le_sqrt ?_
  have hsq : B₁ ^ 2 ≤ B₂ ^ 2 := by nlinarith
  have hc : 1 + B₁ ^ 2 ≤ 1 + B₂ ^ 2 := by linarith
  have hcT : (1 + B₁ ^ 2) * T ≤ (1 + B₂ ^ 2) * T := mul_le_mul_of_nonneg_right hc hT
  have hexp : Real.exp ((1 + B₁ ^ 2) * T) ≤ Real.exp ((1 + B₂ ^ 2) * T) :=
    Real.exp_le_exp.mpr hcT
  have hmul : (1 + B₁ ^ 2) * T * Real.exp ((1 + B₁ ^ 2) * T) ≤
      (1 + B₂ ^ 2) * T * Real.exp ((1 + B₂ ^ 2) * T) :=
    mul_le_mul hcT hexp (Real.exp_pos _).le (by positivity)
  linarith only [hexp, hmul]

/-- Linearized PINN step residual
`ρ_k := h_t + D_p H(x, D û^k) · Dh - Δh + f[û^k]`, Eq. `(7.8)` (`GGKTZ_revised.tex:2672-2681`). -/
def pinnLinearResidual {n : ℕ} (H : Euc n → Euc n → ℝ) (uHat h : Euc n → ℝ → ℝ)
    (x : Euc n) (t : ℝ) : ℝ :=
  timeDerivAt h x t + ⟪gradP H x (spatialGrad uHat x t), spatialGrad h x t⟫_ℝ -
    spatialLapl h x t + pinnResidual H uHat x t

/-- Quadratic Newton remainder
`Q_k := H(x, D û^k + Dh) - H(x, D û^k) - D_p H(x, D û^k) · Dh`, Eq. `(7.15)`. -/
def pinnQuadRemainder {n : ℕ} (H : Euc n → Euc n → ℝ) (uHat h : Euc n → ℝ → ℝ)
    (x : Euc n) (t : ℝ) : ℝ :=
  H x (spatialGrad uHat x t + spatialGrad h x t) - H x (spatialGrad uHat x t) -
    ⟪gradP H x (spatialGrad uHat x t), spatialGrad h x t⟫_ℝ

/-- Deterministic PINN residual certificate indicator
`C_{k+1} := ‖ρ_k‖_{L²(Q_T)} + (M₂ / 2) ‖|Dh|²‖_{L²(Q_T)}`, Eq. `(7.18)`. -/
def pinnCertificate {n : ℕ} (H : Euc n → Euc n → ℝ) (M₂ T : ℝ)
    (uHat h : Euc n → ℝ → ℝ) : ℝ :=
  slabL2Norm n T (pinnLinearResidual H uHat h) +
    (M₂ / 2) * slabL2Norm n T (fun x t ↦ ‖spatialGrad h x t‖ ^ 2)

private lemma continuous_torusL2Sq {n : ℕ} {F : Euc n → ℝ → ℝ}
    (hF : Continuous (fun q : Euc n × ℝ ↦ F q.1 q.2)) :
    Continuous (fun t ↦ torusL2Sq n (fun x ↦ F x t)) := by
  have hc1 : Continuous (fun q : (Fin n → ℝ) × ℝ ↦ F (toEuc q.1) q.2) :=
    hF.comp ((continuous_toEuc n).comp continuous_fst |>.prodMk continuous_snd)
  have heq : (fun t ↦ torusL2Sq n (fun x ↦ F x t)) =
      fun t ↦ ∫ x : Fin n → ℝ,
        ((fun a : ℝ ↦ a ^ 2) ∘ fun q : (Fin n → ℝ) × ℝ ↦ F (toEuc q.1) q.2) (x, t)
        ∂(torusMeasure n) := by
    funext t
    rw [torusL2Sq_def]
    rfl
  rw [heq]
  exact continuous_torusIntegral_of_continuous ((continuous_pow 2).comp hc1)

end Definitions

section LinearEnergy

private lemma pinn_pointwise_young {n : ℕ} {z z_t z_lap η B : ℝ} {b Dz : Euc n}
    (_hB : 0 ≤ B) (hb : ‖b‖ ≤ B)
    (hpde : z_t + ⟪b, Dz⟫_ℝ - z_lap = η) :
    2 * (z * z_t) - 2 * (z * z_lap) - ‖Dz‖ ^ 2 ≤ η ^ 2 + (1 + B ^ 2) * z ^ 2 := by
  have hEq : 2 * (z * z_t) - 2 * (z * z_lap) = 2 * z * η - 2 * z * ⟪b, Dz⟫_ℝ := by
    linear_combination 2 * z * hpde
  have h1 : 2 * z * η ≤ z ^ 2 + η ^ 2 := by nlinarith [sq_nonneg (z - η)]
  have hinner : |⟪b, Dz⟫_ℝ| ≤ B * ‖Dz‖ :=
    (abs_real_inner_le_norm b Dz).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg Dz))
  have habs : |2 * z * ⟪b, Dz⟫_ℝ| ≤ 2 * |z| * (B * ‖Dz‖) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hinner (by positivity)
  have hy2 : 2 * |z| * (B * ‖Dz‖) ≤ B ^ 2 * z ^ 2 + ‖Dz‖ ^ 2 := by
    have hsq : 0 ≤ (‖Dz‖ - B * |z|) ^ 2 := sq_nonneg _
    have hzsq : |z| ^ 2 = z ^ 2 := sq_abs z
    nlinarith only [hsq, hzsq]
  have h2 : -(2 * z * ⟪b, Dz⟫_ℝ) ≤ B ^ 2 * z ^ 2 + ‖Dz‖ ^ 2 :=
    (neg_le_abs _).trans (habs.trans hy2)
  linarith only [hEq, h1, h2]

private lemma pinn_energy_diff_ineq {n : ℕ} {T : ℝ} {z : Euc n → ℝ → ℝ}
    (hz : SmoothPeriodic n T z) {b : Euc n → ℝ → Euc n} {η : Euc n → ℝ → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖b x t‖ ≤ B)
    (hpde : ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T,
      timeDerivAt z x t + ⟪b x t, spatialGrad z x t⟫_ℝ - spatialLapl z x t = η x t)
    (hη_slice : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun x ↦ (η (toEuc x) t) ^ 2) (torusMeasure n))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (2 * ∫ x, z (toEuc x) t * timeDerivAt z (toEuc x) t ∂(torusMeasure n)) +
        torusGradL2Sq n (fun x ↦ z x t) ≤
      torusL2Sq n (fun x ↦ η x t) + (1 + B ^ 2) * torusL2Sq n (fun x ↦ z x t) := by
  let L₁ : (Fin n → ℝ) → ℝ := fun x ↦ 2 * (z (toEuc x) t * timeDerivAt z (toEuc x) t)
  let L₂ : (Fin n → ℝ) → ℝ := fun x ↦ 2 * (z (toEuc x) t * spatialLapl z (toEuc x) t)
  let L₃ : (Fin n → ℝ) → ℝ := fun x ↦ ‖spatialGrad z (toEuc x) t‖ ^ 2
  let R₁ : (Fin n → ℝ) → ℝ := fun x ↦ (η (toEuc x) t) ^ 2
  let R₂ : (Fin n → ℝ) → ℝ := fun x ↦ (1 + B ^ 2) * (z (toEuc x) t) ^ 2
  have hL₁ : Integrable L₁ (torusMeasure n) := integrable_torusMeasure_of_continuous <|
    continuous_const.mul ((hz.cont.comp ((continuous_toEuc n).prodMk continuous_const)).mul
      (hz.cont_timeDeriv.comp ((continuous_toEuc n).prodMk continuous_const)))
  have hL₂ : Integrable L₂ (torusMeasure n) := integrable_torusMeasure_of_continuous <|
    continuous_const.mul ((hz.cont.comp ((continuous_toEuc n).prodMk continuous_const)).mul
      (hz.cont_lapl.comp ((continuous_toEuc n).prodMk continuous_const)))
  have hL₃ : Integrable L₃ (torusMeasure n) := integrable_torusMeasure_of_continuous <|
    (hz.cont_grad.comp ((continuous_toEuc n).prodMk continuous_const)).norm.pow 2
  have hR₁ : Integrable R₁ (torusMeasure n) := hη_slice t ht
  have hR₂ : Integrable R₂ (torusMeasure n) :=
    (integrable_torusMeasure_of_continuous <|
      (hz.cont.comp ((continuous_toEuc n).prodMk continuous_const)).pow 2).const_mul (1 + B ^ 2)
  have hL₁₂ : Integrable (fun x ↦ L₁ x - L₂ x) (torusMeasure n) := hL₁.sub hL₂
  have hL₁₂₃ : Integrable (fun x ↦ (L₁ x - L₂ x) - L₃ x) (torusMeasure n) := hL₁₂.sub hL₃
  have hR₁₂ : Integrable (fun x ↦ R₁ x + R₂ x) (torusMeasure n) := hR₁.add hR₂
  have hle : ∀ x : Fin n → ℝ, (L₁ x - L₂ x) - L₃ x ≤ R₁ x + R₂ x := fun x ↦
    pinn_pointwise_young hB (hb (toEuc x) t ht) (hpde (toEuc x) t ht)
  have hint := MeasureTheory.integral_mono_ae hL₁₂₃ hR₁₂ (Filter.Eventually.of_forall hle)
  rw [integral_sub hL₁₂ hL₃, integral_sub hL₁ hL₂, integral_add hR₁ hR₂] at hint
  have iL₁ : ∫ x, L₁ x ∂(torusMeasure n) =
      2 * ∫ x, z (toEuc x) t * timeDerivAt z (toEuc x) t ∂(torusMeasure n) :=
    integral_const_mul 2 _
  have iL₂ : ∫ x, L₂ x ∂(torusMeasure n) = -2 * torusGradL2Sq n (fun x ↦ z x t) := by
    have hmul : ∫ x, L₂ x ∂(torusMeasure n) =
        2 * ∫ x, z (toEuc x) t * spatialLapl z (toEuc x) t ∂(torusMeasure n) :=
      integral_const_mul 2 _
    rw [hmul, periodic_ibp_laplacian hz t]
    ring
  have iL₃ : ∫ x, L₃ x ∂(torusMeasure n) = torusGradL2Sq n (fun x ↦ z x t) :=
    (torusGradL2Sq_eq_norm_spatialGrad_sq z t).symm
  have iR₂ : ∫ x, R₂ x ∂(torusMeasure n) = (1 + B ^ 2) * torusL2Sq n (fun x ↦ z x t) := by
    rw [torusL2Sq_def]
    exact integral_const_mul (1 + B ^ 2) _
  rw [iL₁, iL₂, iL₃, iR₂] at hint
  have hR₁_eq : ∫ x, R₁ x ∂(torusMeasure n) = torusL2Sq n (fun x ↦ η x t) := by
    rw [torusL2Sq_def]
  rw [hR₁_eq] at hint
  linarith only [hint]

/-- **Lemma 7.1 (`lem:pinn-linear-energy`, `GGKTZ_revised.tex:2697-2770`)**:
If `z` is a smooth `2π`-periodic solution of `z_t + b · Dz - Δz = η` on `𝕋ⁿ × [0, T]` with
`z(·, 0) = 0` and `‖b‖_{L^∞} ≤ B`, then `‖z‖_{E(Q_T)} ≤ C(T, B) ‖η‖_{L²(Q_T)}`. -/
theorem lemma_7_1_pinn_linear_energy
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {z : Euc n → ℝ → ℝ} (hz : SmoothPeriodic n T z)
    {b : Euc n → ℝ → Euc n} {η : Euc n → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖b x t‖ ≤ B)
    (hpde : ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T,
      timeDerivAt z x t + ⟪b x t, spatialGrad z x t⟫_ℝ - spatialLapl z x t = η x t)
    (hinit : ∀ x : Euc n, z x 0 = 0)
    (hη_slice : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun x ↦ (η (toEuc x) t) ^ 2) (torusMeasure n))
    (hη_t : IntervalIntegrable (fun t ↦ torusL2Sq n (fun x ↦ η x t)) volume 0 T) :
    energyNorm n T z ≤ pinnEnergyConst T B * slabL2Norm n T η := by
  let c : ℝ := 1 + B ^ 2
  let E : ℝ → ℝ := fun t ↦ torusL2Sq n (fun x ↦ z x t)
  let E' : ℝ → ℝ := fun t ↦ 2 * ∫ x, z (toEuc x) t * timeDerivAt z (toEuc x) t ∂(torusMeasure n)
  let G : ℝ → ℝ := fun t ↦ torusGradL2Sq n (fun x ↦ z x t)
  let F : ℝ → ℝ := fun t ↦ torusL2Sq n (fun x ↦ η x t)
  have hc_pos : 0 < c := by positivity
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (E' t) t := fun t ↦ hasDerivAt_torusL2Sq hz t
  have hE_cont : Continuous E := continuous_iff_continuousAt.mpr fun t ↦ (hE_deriv t).continuousAt
  have hE'_cont : Continuous E' := continuous_const.mul <| continuous_torusIntegral_of_continuous <|
    (hz.cont.comp ((continuous_toEuc n).comp continuous_fst |>.prodMk continuous_snd)).mul
      (hz.cont_timeDeriv.comp ((continuous_toEuc n).comp continuous_fst |>.prodMk continuous_snd))
  have hG_cont : Continuous G := by
    have heq : G = fun t ↦ ∫ x, ‖spatialGrad z (toEuc x) t‖ ^ 2 ∂(torusMeasure n) := by
      funext t; exact torusGradL2Sq_eq_norm_spatialGrad_sq z t
    rw [heq]
    exact continuous_torusIntegral_of_continuous <|
      ((hz.cont_grad.comp
        ((continuous_toEuc n).comp continuous_fst |>.prodMk continuous_snd)).norm.pow 2)
  have hE0 : E 0 = 0 := by simp [E, torusL2Sq_def, hinit]
  have hineq : ∀ t ∈ Set.Icc (0 : ℝ) T, E' t + G t ≤ F t + c * E t := fun t ht ↦
    pinn_energy_diff_ineq hz hB hb hpde hη_slice ht
  have hEt_bound : ∀ t₀ ∈ Set.Icc (0 : ℝ) T, E t₀ ≤ Real.exp (c * T) * slabL2Sq n T η := by
    intro t₀ ht₀
    let φ : ℝ → ℝ := fun s ↦ Real.exp (-c * s) * E s
    let φ' : ℝ → ℝ := fun s ↦ Real.exp (-c * s) * (E' s - c * E s)
    have hφ_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t₀, HasDerivAt φ (φ' s) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -c * r) (-c) s := by
        simpa using (hasDerivAt_id s).const_mul (-c)
      have hexp : HasDerivAt (fun r ↦ Real.exp (-c * r)) (Real.exp (-c * s) * (-c)) s :=
        (Real.hasDerivAt_exp (-c * s)).comp s hlin
      convert hexp.mul (hE_deriv s) using 1
      dsimp only [φ']
      ring
    have hφ'_cont : Continuous φ' :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hE'_cont.sub (continuous_const.mul hE_cont))
    have hsub : Set.uIcc (0 : ℝ) t₀ ⊆ Set.uIcc (0 : ℝ) T :=
      Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (by rw [Set.uIcc_of_le hT]; exact ht₀)
    have hF_t₀ : IntervalIntegrable F volume 0 t₀ := hη_t.mono_set hsub
    have hle_pt : ∀ s ∈ Set.Icc (0 : ℝ) t₀, φ' s ≤ F s := by
      intro s hs
      have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht₀.2⟩
      have h1 : E' s - c * E s ≤ F s := by
        have hG0 : 0 ≤ G s := torusGradL2Sq_nonneg _
        linarith only [hineq s hsT, hG0]
      have hexp_pos : 0 ≤ Real.exp (-c * s) := (Real.exp_pos _).le
      have hexp_le : Real.exp (-c * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hc_pos])
      calc φ' s = Real.exp (-c * s) * (E' s - c * E s) := rfl
        _ ≤ Real.exp (-c * s) * F s := mul_le_mul_of_nonneg_left h1 hexp_pos
        _ ≤ 1 * F s := mul_le_mul_of_nonneg_right hexp_le (torusL2Sq_nonneg _)
        _ = F s := one_mul _
    have hint1 : φ t₀ - φ 0 ≤ ∫ s in (0 : ℝ)..t₀, F s := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv
        (hφ'_cont.intervalIntegrable (μ := volume) 0 t₀)]
      exact intervalIntegral.integral_mono_on ht₀.1
        (hφ'_cont.intervalIntegrable (μ := volume) 0 t₀) hF_t₀ hle_pt
    have hint2 : ∫ s in (0 : ℝ)..t₀, F s ≤ slabL2Sq n T η := by
      rw [slabL2Sq_def]
      exact intervalIntegral.integral_mono_interval (le_refl 0) ht₀.1 ht₀.2
        (Filter.Eventually.of_forall fun _ ↦ torusL2Sq_nonneg _) hη_t
    have hφ0 : φ 0 = 0 := by simp [φ, hE0]
    rw [hφ0, sub_zero] at hint1
    have hφt₀ : Real.exp (-c * t₀) * E t₀ ≤ slabL2Sq n T η := hint1.trans hint2
    have hE_mul : E t₀ ≤ Real.exp (c * t₀) * slabL2Sq n T η := by
      have hpos : 0 < Real.exp (c * t₀) := Real.exp_pos _
      have h1 := mul_le_mul_of_nonneg_left hφt₀ hpos.le
      have hexp_id : Real.exp (c * t₀) * (Real.exp (-c * t₀) * E t₀) = E t₀ := by
        rw [← mul_assoc, ← Real.exp_add]
        simp [mul_comm]
      rwa [hexp_id] at h1
    exact hE_mul.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht₀.2 hc_pos.le)) (slabL2Sq_nonneg hT η))
  have hsSup : sSup (E '' Set.Icc (0 : ℝ) T) ≤ Real.exp (c * T) * slabL2Sq n T η := by
    refine csSup_le ⟨E 0, ⟨0, ⟨le_refl 0, hT⟩, rfl⟩⟩ ?_
    rintro y ⟨t₀, ht₀, rfl⟩
    exact hEt_bound t₀ ht₀
  have hG_int : ∫ t in (0 : ℝ)..T, G t ≤ (1 + c * T * Real.exp (c * T)) * slabL2Sq n T η := by
    have hG_pt : ∀ t ∈ Set.Icc (0 : ℝ) T,
        G t ≤ (F t + c * (Real.exp (c * T) * slabL2Sq n T η)) - E' t := fun t ht ↦ by
      have hEt := hEt_bound t ht
      nlinarith only [hineq t ht, hEt, hc_pos]
    have hRHS_int : IntervalIntegrable
        (fun t ↦ (F t + c * (Real.exp (c * T) * slabL2Sq n T η)) - E' t) volume 0 T :=
      (hη_t.add intervalIntegrable_const).sub (hE'_cont.intervalIntegrable (μ := volume) 0 T)
    have h1 := intervalIntegral.integral_mono_on hT
      (hG_cont.intervalIntegrable (μ := volume) 0 T) hRHS_int hG_pt
    have hE_ftc : ∫ t in (0 : ℝ)..T, E' t = E T - E 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hE_deriv t)
        (hE'_cont.intervalIntegrable (μ := volume) 0 T)
    rw [intervalIntegral.integral_sub (hη_t.add intervalIntegrable_const)
      (hE'_cont.intervalIntegrable (μ := volume) 0 T),
      intervalIntegral.integral_add hη_t intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hE_ftc, hE0, sub_zero] at h1
    have hET0 : 0 ≤ E T := torusL2Sq_nonneg _
    have hF_eq : ∫ t in (0 : ℝ)..T, F t = slabL2Sq n T η := by rw [slabL2Sq_def]
    rw [hF_eq] at h1
    linarith only [h1, hET0]
  have hsq : energyNormSq n T z ≤ (pinnEnergyConst T B) ^ 2 * slabL2Sq n T η := by
    have hinner_nonneg : 0 ≤ Real.exp (c * T) + 1 + c * T * Real.exp (c * T) := by positivity
    rw [pinnEnergyConst, Real.sq_sqrt hinner_nonneg, energyNormSq_def]
    have hsum : sSup (E '' Set.Icc (0 : ℝ) T) + ∫ t in (0 : ℝ)..T, G t ≤
        Real.exp (c * T) * slabL2Sq n T η + (1 + c * T * Real.exp (c * T)) * slabL2Sq n T η :=
      add_le_add hsSup hG_int
    calc sSup (E '' Set.Icc (0 : ℝ) T) + ∫ t in (0 : ℝ)..T, G t
        ≤ Real.exp (c * T) * slabL2Sq n T η +
            (1 + c * T * Real.exp (c * T)) * slabL2Sq n T η := hsum
      _ = (Real.exp ((1 + B ^ 2) * T) + 1 +
            (1 + B ^ 2) * T * Real.exp ((1 + B ^ 2) * T)) * slabL2Sq n T η := by
          dsimp only [c]; ring
  calc energyNorm n T z = Real.sqrt (energyNormSq n T z) := by rw [energyNorm_def]
    _ ≤ Real.sqrt ((pinnEnergyConst T B) ^ 2 * slabL2Sq n T η) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((pinnEnergyConst T B) ^ 2) * Real.sqrt (slabL2Sq n T η) :=
        Real.sqrt_mul (sq_nonneg _) _
    _ = pinnEnergyConst T B * slabL2Norm n T η := by
        rw [Real.sqrt_sq (pinnEnergyConst_nonneg T B), slabL2Norm_def]

end LinearEnergy

section NonlinearAndCertificate

private lemma ftc_gradP_inner {n : ℕ} {H : Euc n → Euc n → ℝ} {M₁ M₂ : ℝ}
    (hH : PinnHamBound H M₁ M₂) (x p₀ w : Euc n) :
    H x (p₀ + w) - H x p₀ =
      ⟪∫ s in (0 : ℝ)..1, gradP H x (p₀ + s • w), w⟫_ℝ := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ (H x)) := (hH.smooth_p x).fderiv_right (by norm_num)
  have hda : Differentiable ℝ (H x) := (hH.smooth_p x).differentiable (by norm_num)
  let φ : ℝ → ℝ := fun s ↦ H x (p₀ + s • w)
  let φ' : ℝ → ℝ := fun s ↦ ⟪gradP H x (p₀ + s • w), w⟫_ℝ
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' s) s := fun s _ ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ p₀ + t • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add p₀
    have hc : HasDerivAt φ ((fderiv ℝ (H x) (p₀ + s • w)) w) s :=
      (hda (p₀ + s • w)).hasFDerivAt.comp_hasDerivAt s hline
    exact hc.congr_deriv (by dsimp only [φ']; rw [gradP_def, inner_covectorToEucL])
  have hgrad_cont : Continuous (fun s : ℝ ↦ gradP H x (p₀ + s • w)) := by
    have heq : (fun s : ℝ ↦ gradP H x (p₀ + s • w)) =
        fun s ↦ covectorToEucL n (fderiv ℝ (H x) (p₀ + s • w)) := by
      funext s; exact gradP_def H x _
    rw [heq]
    exact (covectorToEucL n).continuous.comp
      (hf1.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hφ'_cont : Continuous φ' := hgrad_cont.inner continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hφ'_cont.intervalIntegrable (μ := volume) 0 1)
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) (innerSL ℝ w)
    (hgrad_cont.intervalIntegrable (μ := volume) 0 1)
  have hleft : (∫ s in (0 : ℝ)..1, ⟪gradP H x (p₀ + s • w), w⟫_ℝ) =
      ∫ s in (0 : ℝ)..1, (innerSL ℝ w) (gradP H x (p₀ + s • w)) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [innerSL_apply_apply, real_inner_comm]
  rw [hleft, hcomm, innerSL_apply_apply, real_inner_comm] at hftc
  simpa [φ] using hftc.symm

/-- **Lemma 7.2 (`lem:pinn-nonlinear-stability`, `GGKTZ_revised.tex:2772-2818`)**:
If `u, v` are smooth `2π`-periodic with `u(·,0) = v(·,0) = g`, `f[u] = 0`, `f[v] = η` on `Q_T`,
and `H` satisfies `PinnHamBound H M₁ M₂`, then
`‖v - u‖_{E(Q_T)} ≤ C(T, M₁) ‖η‖_{L²(Q_T)}`. -/
theorem lemma_7_2_pinn_nonlinear_stability
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {H : Euc n → Euc n → ℝ} {M₁ M₂ : ℝ}
    (hH : PinnHamBound H M₁ M₂) {g : Euc n → ℝ} {u v η : Euc n → ℝ → ℝ}
    (hu : SmoothPeriodic n T u) (hv : SmoothPeriodic n T v)
    (hu_init : ∀ x : Euc n, u x 0 = g x) (hv_init : ∀ x : Euc n, v x 0 = g x)
    (hu_pde : ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T, pinnResidual H u x t = 0)
    (hv_pde : ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T, pinnResidual H v x t = η x t)
    (hη_slice : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun x ↦ (η (toEuc x) t) ^ 2) (torusMeasure n))
    (hη_t : IntervalIntegrable (fun t ↦ torusL2Sq n (fun x ↦ η x t)) volume 0 T) :
    energyNorm n T (fun x t ↦ v x t - u x t) ≤ pinnEnergyConst T M₁ * slabL2Norm n T η := by
  let e : Euc n → ℝ → ℝ := fun x t ↦ v x t - u x t
  have he : SmoothPeriodic n T e := hv.sub hu
  let b : Euc n → ℝ → Euc n := fun x t ↦
    ∫ s in (0 : ℝ)..1, gradP H x (spatialGrad u x t + s • spatialGrad e x t)
  have hb : ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖b x t‖ ≤ M₁ := fun x t _ ↦ by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M₁) (f := fun s ↦ gradP H x (spatialGrad u x t + s • spatialGrad e x t))
      fun s _ ↦ hH.gradP_bound x _
    simpa only [sub_zero, abs_one, mul_one] using hbd
  have hpde : ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T,
      timeDerivAt e x t + ⟪b x t, spatialGrad e x t⟫_ℝ - spatialLapl e x t = η x t := by
    intro x t ht
    have hftc := ftc_gradP_inner hH x (spatialGrad u x t) (spatialGrad e x t)
    have hgrad_sum : spatialGrad u x t + spatialGrad e x t = spatialGrad v x t := by
      dsimp only [e]
      rw [spatialGrad_sub hv hu]
      exact add_sub_cancel (spatialGrad u x t) (spatialGrad v x t)
    rw [hgrad_sum] at hftc
    have hru := hu_pde x t ht
    have hrv := hv_pde x t ht
    dsimp only [pinnResidual] at hru hrv
    dsimp only [e, b]
    rw [timeDerivAt_sub hv hu, spatialLapl_sub hv hu, ← hftc]
    linarith only [hru, hrv]
  have hinit : ∀ x : Euc n, e x 0 = 0 := fun x ↦ by simp [e, hv_init x, hu_init x]
  exact lemma_7_1_pinn_linear_energy hT he hH.M₁_nonneg hb hpde hinit hη_slice hη_t

private lemma integral_one_sub_half : ∫ s in (0 : ℝ)..1, (1 - s) = (1 / 2 : ℝ) := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ 2 / 2) (1 - s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - s) ^ 1 * (-1)) s :=
      ((hasDerivAt_id s).const_sub 1).pow 2
    convert h1.neg.div_const 2 using 1
    ring
  have hi : IntervalIntegrable (fun s : ℝ ↦ 1 - s) volume 0 1 :=
    (continuous_const.sub continuous_id).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  norm_num

/-- **Lemma 7.3 (`lem:pinn-residual-identity`, `GGKTZ_revised.tex:2820-2894`)**:
For `û^k + h^k` with `PinnHamBound H M₁ M₂`,
1. `f[û^k + h^k] = ρ_k + Q_k` everywhere;
2. `‖Q_k‖_{L²(Q_T)} ≤ (M₂ / 2) ‖|Dh^k|²‖_{L²(Q_T)}`. -/
theorem lemma_7_3_pinn_residual_identity
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {H : Euc n → Euc n → ℝ} {M₁ M₂ : ℝ}
    (hH : PinnHamBound H M₁ M₂) {uHat h : Euc n → ℝ → ℝ}
    (huHat : SmoothPeriodic n T uHat) (hh : SmoothPeriodic n T h) :
    (∀ (x : Euc n) (t : ℝ),
      pinnResidual H (fun y s ↦ uHat y s + h y s) x t =
        pinnLinearResidual H uHat h x t + pinnQuadRemainder H uHat h x t) ∧
    slabL2Norm n T (pinnQuadRemainder H uHat h) ≤
      (M₂ / 2) * slabL2Norm n T (fun x t ↦ ‖spatialGrad h x t‖ ^ 2) := by
  refine ⟨fun x t ↦ ?_, ?_⟩
  · simp only [pinnResidual, pinnLinearResidual, pinnQuadRemainder,
      timeDerivAt_add huHat hh, spatialGrad_add huHat hh, spatialLapl_add huHat hh]
    ring
  · have hpt : ∀ (x : Euc n) (t : ℝ),
        |pinnQuadRemainder H uHat h x t| ≤ (M₂ / 2) * ‖spatialGrad h x t‖ ^ 2 := by
      intro x t
      let p₀ := spatialGrad uHat x t
      let w := spatialGrad h x t
      have htay := taylor_remainder_integral (hH.smooth_p x) p₀ w
      have hgrad : fderiv ℝ (H x) p₀ w = ⟪gradP H x p₀, w⟫_ℝ := by
        rw [gradP_def, inner_covectorToEucL]
      rw [hgrad] at htay
      have hQ_eq : pinnQuadRemainder H uHat h x t =
          ∫ s in (0 : ℝ)..1, (1 - s) * hessPP H x (p₀ + s • w) w w := by
        rw [pinnQuadRemainder]
        change H x (p₀ + w) - H x p₀ - ⟪gradP H x p₀, w⟫_ℝ = _
        rw [htay]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [hessPP_def]
      have hbd_s : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
          ‖(1 - s) * hessPP H x (p₀ + s • w) w w‖ ≤ (1 - s) * (M₂ * ‖w‖ ^ 2) := fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 hs.2)]
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hs.2)
        rw [← Real.norm_eq_abs]
        refine (ContinuousLinearMap.le_opNorm₂ _ w w).trans ?_
        have hb := hH.hessPP_bound x (p₀ + s • w)
        exact (mul_le_mul (mul_le_mul hb (le_refl ‖w‖) (norm_nonneg _) hH.M₂_nonneg)
          (le_refl ‖w‖) (norm_nonneg _) (mul_nonneg hH.M₂_nonneg (norm_nonneg w))).trans_eq (by
          ring)
      have hint1 := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (MeasureTheory.ae_of_all _ hbd_s)
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable
          (μ := volume) 0 1)
      have hint2 : ∫ s in (0 : ℝ)..1, (1 - s) * (M₂ * ‖w‖ ^ 2) = (M₂ / 2) * ‖w‖ ^ 2 := by
        rw [intervalIntegral.integral_mul_const, integral_one_sub_half]
        ring
      rw [hQ_eq]
      simpa only [Real.norm_eq_abs] using hint1.trans_eq hint2
    have hcont_Q : Continuous (fun q : Euc n × ℝ ↦ pinnQuadRemainder H uHat h q.1 q.2) := by
      have hc1 : Continuous (fun q : Euc n × ℝ ↦
          H q.1 (spatialGrad uHat q.1 q.2 + spatialGrad h q.1 q.2)) :=
        hH.cont.comp (continuous_fst.prodMk (huHat.cont_grad.add hh.cont_grad))
      have hc2 : Continuous (fun q : Euc n × ℝ ↦ H q.1 (spatialGrad uHat q.1 q.2)) :=
        hH.cont.comp (continuous_fst.prodMk huHat.cont_grad)
      have hc3 : Continuous (fun q : Euc n × ℝ ↦
          ⟪gradP H q.1 (spatialGrad uHat q.1 q.2), spatialGrad h q.1 q.2⟫_ℝ) :=
        (hH.cont_gradP.comp (continuous_fst.prodMk huHat.cont_grad)).inner hh.cont_grad
      exact (hc1.sub hc2).sub hc3
    have hcont_W : Continuous (fun q : Euc n × ℝ ↦ ‖spatialGrad h q.1 q.2‖ ^ 2) :=
      hh.cont_grad.norm.pow 2
    have hQ_t_int : IntervalIntegrable
        (fun t ↦ torusL2Sq n (fun x ↦ pinnQuadRemainder H uHat h x t)) volume 0 T :=
      (continuous_torusL2Sq hcont_Q).intervalIntegrable 0 T
    have hW_t_int : IntervalIntegrable
        (fun t ↦ torusL2Sq n (fun x ↦ ‖spatialGrad h x t‖ ^ 2)) volume 0 T :=
      (continuous_torusL2Sq hcont_W).intervalIntegrable 0 T
    have hslice_le : ∀ t ∈ Set.Icc (0 : ℝ) T,
        torusL2Sq n (fun x ↦ pinnQuadRemainder H uHat h x t) ≤
          (M₂ / 2) ^ 2 * torusL2Sq n (fun x ↦ ‖spatialGrad h x t‖ ^ 2) := by
      intro t _
      have hL : Integrable (fun x : Fin n → ℝ ↦ (pinnQuadRemainder H uHat h (toEuc x) t) ^ 2)
          (torusMeasure n) :=
        integrable_torusMeasure_of_continuous <|
          (hcont_Q.comp ((continuous_toEuc n).prodMk continuous_const)).pow 2
      have hR : Integrable
          (fun x : Fin n → ℝ ↦ (M₂ / 2) ^ 2 * (‖spatialGrad h (toEuc x) t‖ ^ 2) ^ 2)
          (torusMeasure n) :=
        (integrable_torusMeasure_of_continuous <|
          (hcont_W.comp ((continuous_toEuc n).prodMk continuous_const)).pow 2).const_mul
          ((M₂ / 2) ^ 2)
      have hpt_sq : ∀ x : Fin n → ℝ,
          (pinnQuadRemainder H uHat h (toEuc x) t) ^ 2 ≤
            (M₂ / 2) ^ 2 * (‖spatialGrad h (toEuc x) t‖ ^ 2) ^ 2 := fun x ↦ by
        have hx := hpt (toEuc x) t
        have hsq : |pinnQuadRemainder H uHat h (toEuc x) t| ^ 2 ≤
            ((M₂ / 2) * ‖spatialGrad h (toEuc x) t‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hx 2
        rw [sq_abs] at hsq
        exact hsq.trans_eq (by ring)
      have hm := MeasureTheory.integral_mono_ae hL hR (Filter.Eventually.of_forall hpt_sq)
      simpa only [torusL2Sq_def, integral_const_mul] using hm
    have hslab_le : slabL2Sq n T (pinnQuadRemainder H uHat h) ≤
        (M₂ / 2) ^ 2 * slabL2Sq n T (fun x t ↦ ‖spatialGrad h x t‖ ^ 2) := by
      rw [slabL2Sq_def, slabL2Sq_def]
      have h1 := intervalIntegral.integral_mono_on hT hQ_t_int (hW_t_int.const_mul ((M₂ / 2) ^ 2))
        hslice_le
      simpa only [intervalIntegral.integral_const_mul] using h1
    calc slabL2Norm n T (pinnQuadRemainder H uHat h)
        = Real.sqrt (slabL2Sq n T (pinnQuadRemainder H uHat h)) := by rw [slabL2Norm_def]
      _ ≤ Real.sqrt ((M₂ / 2) ^ 2 * slabL2Sq n T (fun x t ↦ ‖spatialGrad h x t‖ ^ 2)) :=
          Real.sqrt_le_sqrt hslab_le
      _ = Real.sqrt ((M₂ / 2) ^ 2) *
            Real.sqrt (slabL2Sq n T (fun x t ↦ ‖spatialGrad h x t‖ ^ 2)) :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = (M₂ / 2) * slabL2Norm n T (fun x t ↦ ‖spatialGrad h x t‖ ^ 2) := by
          rw [Real.sqrt_sq (by linarith only [hH.M₂_nonneg]), slabL2Norm_def]

/-- **Theorem 7.4 (`thm:pinn-aposteriori`, `GGKTZ_revised.tex:2896-2974`)**:
A posteriori PINN residual certificate for one inexact Newton update `û^{k+1} = û^k + h^k`:
`‖û^{k+1} - u‖_{E(Q_T)} ≤ C(T, M₁) C_{k+1}`. -/
theorem theorem_7_4_pinn_aposteriori
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {H : Euc n → Euc n → ℝ} {M₁ M₂ : ℝ}
    (hH : PinnHamBound H M₁ M₂) {g : Euc n → ℝ} {u uHat h : Euc n → ℝ → ℝ}
    (hu : SmoothPeriodic n T u) (huHat : SmoothPeriodic n T uHat) (hh : SmoothPeriodic n T h)
    (hu_init : ∀ x : Euc n, u x 0 = g x)
    (huHat_init : ∀ x : Euc n, uHat x 0 = g x)
    (hh_init : ∀ x : Euc n, h x 0 = 0)
    (hu_pde : ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T, pinnResidual H u x t = 0) :
    energyNorm n T (fun x t ↦ (uHat x t + h x t) - u x t) ≤
      pinnEnergyConst T M₁ * pinnCertificate H M₂ T uHat h := by
  let v : Euc n → ℝ → ℝ := fun x t ↦ uHat x t + h x t
  have hv : SmoothPeriodic n T v := huHat.add hh
  have hv_init : ∀ x : Euc n, v x 0 = g x := fun x ↦ by simp [v, huHat_init x, hh_init x]
  have hres := lemma_7_3_pinn_residual_identity hT hH huHat hh
  let η : Euc n → ℝ → ℝ := fun x t ↦
    pinnLinearResidual H uHat h x t + pinnQuadRemainder H uHat h x t
  have hv_pde : ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T, pinnResidual H v x t = η x t :=
    fun x t _ ↦ hres.1 x t
  have hcont_lin : Continuous (fun q : Euc n × ℝ ↦ pinnLinearResidual H uHat h q.1 q.2) := by
    have hR : Continuous (fun q : Euc n × ℝ ↦ pinnResidual H uHat q.1 q.2) :=
      (huHat.cont_timeDeriv.add (hH.cont.comp (continuous_fst.prodMk huHat.cont_grad))).sub
        huHat.cont_lapl
    have hb : Continuous (fun q : Euc n × ℝ ↦
        ⟪gradP H q.1 (spatialGrad uHat q.1 q.2), spatialGrad h q.1 q.2⟫_ℝ) :=
      (hH.cont_gradP.comp (continuous_fst.prodMk huHat.cont_grad)).inner hh.cont_grad
    exact ((hh.cont_timeDeriv.add hb).sub hh.cont_lapl).add hR
  have hcont_Q : Continuous (fun q : Euc n × ℝ ↦ pinnQuadRemainder H uHat h q.1 q.2) := by
    have hc1 : Continuous (fun q : Euc n × ℝ ↦
        H q.1 (spatialGrad uHat q.1 q.2 + spatialGrad h q.1 q.2)) :=
      hH.cont.comp (continuous_fst.prodMk (huHat.cont_grad.add hh.cont_grad))
    have hc2 : Continuous (fun q : Euc n × ℝ ↦ H q.1 (spatialGrad uHat q.1 q.2)) :=
      hH.cont.comp (continuous_fst.prodMk huHat.cont_grad)
    have hc3 : Continuous (fun q : Euc n × ℝ ↦
        ⟪gradP H q.1 (spatialGrad uHat q.1 q.2), spatialGrad h q.1 q.2⟫_ℝ) :=
      (hH.cont_gradP.comp (continuous_fst.prodMk huHat.cont_grad)).inner hh.cont_grad
    exact (hc1.sub hc2).sub hc3
  have hρ_slice : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun x ↦ (pinnLinearResidual H uHat h (toEuc x) t) ^ 2) (torusMeasure n) :=
    fun t _ ↦ integrable_torusMeasure_of_continuous <|
      (hcont_lin.comp ((continuous_toEuc n).prodMk continuous_const)).pow 2
  have hQ_slice : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun x ↦ (pinnQuadRemainder H uHat h (toEuc x) t) ^ 2) (torusMeasure n) :=
    fun t _ ↦ integrable_torusMeasure_of_continuous <|
      (hcont_Q.comp ((continuous_toEuc n).prodMk continuous_const)).pow 2
  have hρQ_slice : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun x ↦ pinnLinearResidual H uHat h (toEuc x) t *
        pinnQuadRemainder H uHat h (toEuc x) t) (torusMeasure n) :=
    fun t _ ↦ integrable_torusMeasure_of_continuous <|
      (hcont_lin.comp ((continuous_toEuc n).prodMk continuous_const)).mul
        (hcont_Q.comp ((continuous_toEuc n).prodMk continuous_const))
  have hη_slice : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun x ↦ (η (toEuc x) t) ^ 2) (torusMeasure n) :=
    fun t _ ↦ integrable_torusMeasure_of_continuous <|
      ((hcont_lin.add hcont_Q).comp ((continuous_toEuc n).prodMk continuous_const)).pow 2
  have hρ_t : IntervalIntegrable
      (fun t ↦ torusL2Sq n (fun x ↦ pinnLinearResidual H uHat h x t)) volume 0 T :=
    (continuous_torusL2Sq hcont_lin).intervalIntegrable 0 T
  have hQ_t : IntervalIntegrable
      (fun t ↦ torusL2Sq n (fun x ↦ pinnQuadRemainder H uHat h x t)) volume 0 T :=
    (continuous_torusL2Sq hcont_Q).intervalIntegrable 0 T
  have hρQ_t : IntervalIntegrable
      (fun t ↦ ∫ x, pinnLinearResidual H uHat h (toEuc x) t *
        pinnQuadRemainder H uHat h (toEuc x) t ∂(torusMeasure n)) volume 0 T := by
    refine (continuous_torusIntegral_of_continuous
      (F := fun q : (Fin n → ℝ) × ℝ ↦
        pinnLinearResidual H uHat h (toEuc q.1) q.2 *
          pinnQuadRemainder H uHat h (toEuc q.1) q.2) ?_).intervalIntegrable 0 T
    exact (hcont_lin.comp ((continuous_toEuc n).comp continuous_fst |>.prodMk continuous_snd)).mul
      (hcont_Q.comp ((continuous_toEuc n).comp continuous_fst |>.prodMk continuous_snd))
  have hη_t : IntervalIntegrable (fun t ↦ torusL2Sq n (fun x ↦ η x t)) volume 0 T :=
    (continuous_torusL2Sq (hcont_lin.add hcont_Q)).intervalIntegrable 0 T
  have hstab := lemma_7_2_pinn_nonlinear_stability hT hH hu hv hu_init hv_init hu_pde hv_pde
    hη_slice hη_t
  have htri : slabL2Norm n T η ≤
      slabL2Norm n T (pinnLinearResidual H uHat h) + slabL2Norm n T (pinnQuadRemainder H uHat h) :=
    slabL2Norm_add_le hT hρ_slice hQ_slice hρQ_slice hρ_t hQ_t hρQ_t
  have hcert : slabL2Norm n T η ≤ pinnCertificate H M₂ T uHat h :=
    htri.trans (add_le_add (le_refl _) hres.2)
  exact hstab.trans (mul_le_mul_of_nonneg_left hcert (pinnEnergyConst_nonneg T M₁))

/-- Remark after Theorem 7.4 (`GGKTZ_revised.tex:2988-2992`):
`‖|Dh^k|²‖_{L²(Q_T)} = ‖Dh^k‖²_{L⁴(Q_T)}`. -/
lemma slabL2Norm_gradSq_eq_L4_sq (n : ℕ) (T : ℝ) (h : Euc n → ℝ → ℝ) :
    slabL2Norm n T (fun x t ↦ ‖spatialGrad h x t‖ ^ 2) =
      (Real.sqrt (Real.sqrt
        (∫ t in (0 : ℝ)..T, ∫ x, ‖spatialGrad h (toEuc x) t‖ ^ 4 ∂(torusMeasure n)))) ^ 2 := by
  have heq : slabL2Sq n T (fun x t ↦ ‖spatialGrad h x t‖ ^ 2) =
      ∫ t in (0 : ℝ)..T, ∫ x, ‖spatialGrad h (toEuc x) t‖ ^ 4 ∂(torusMeasure n) := by
    rw [slabL2Sq_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [torusL2Sq_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  rw [slabL2Norm_def, heq, Real.sq_sqrt (Real.sqrt_nonneg _)]

/-- Algorithmic calibration ratio bound (`GGKTZ_revised.tex:3006-3015`):
whenever `C_{k+1} > 0`, `‖û^{k+1} - u‖_{E(Q_T)} / C_{k+1} ≤ C(T, M₁)`. -/
theorem pinn_calibration_ratio_le
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {H : Euc n → Euc n → ℝ} {M₁ M₂ : ℝ}
    (hH : PinnHamBound H M₁ M₂) {g : Euc n → ℝ} {u uHat h : Euc n → ℝ → ℝ}
    (hu : SmoothPeriodic n T u) (huHat : SmoothPeriodic n T uHat) (hh : SmoothPeriodic n T h)
    (hu_init : ∀ x : Euc n, u x 0 = g x)
    (huHat_init : ∀ x : Euc n, uHat x 0 = g x)
    (hh_init : ∀ x : Euc n, h x 0 = 0)
    (hu_pde : ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T, pinnResidual H u x t = 0)
    (hC_pos : 0 < pinnCertificate H M₂ T uHat h) :
    energyNorm n T (fun x t ↦ (uHat x t + h x t) - u x t) / pinnCertificate H M₂ T uHat h ≤
      pinnEnergyConst T M₁ := by
  rw [div_le_iff₀ hC_pos]
  exact theorem_7_4_pinn_aposteriori hT hH hu huHat hh hu_init huHat_init hh_init hu_pde

end NonlinearAndCertificate

section WitnessSection7

/-- Non-degenerate Section 7 Hamiltonian `H(x, p) = √(1 + p₀²) - 1` (`H(x, 0) = 0`)
on `𝕋¹` (`n = 1`). -/
def witnessHam7 : Euc 1 → Euc 1 → ℝ :=
  fun _ p ↦ Real.sqrt (1 + (p 0) ^ 2) - 1

private def coord0L : Euc 1 →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single (0 : Fin 1) 1)

private lemma coord0L_apply (p : Euc 1) : coord0L p = p 0 := by
  rw [coord0L, innerSL_apply_apply, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  simp

private lemma norm_coord0L_le : ‖coord0L‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
  rw [one_mul, coord0L_apply, Real.norm_eq_abs, EuclideanSpace.norm_eq]
  rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs]

private lemma witnessHam7_bound : PinnHamBound witnessHam7 1 1 := by
  let ϕ : ℝ → ℝ := fun r ↦ Real.sqrt (1 + r ^ 2) - 1
  let ϕ' : ℝ → ℝ := fun r ↦ r / Real.sqrt (1 + r ^ 2)
  let ϕ'' : ℝ → ℝ := fun r ↦ 1 / ((1 + r ^ 2) * Real.sqrt (1 + r ^ 2))
  have hϕ_der : ∀ r : ℝ, HasDerivAt ϕ (ϕ' r) r := fun r ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * r) r := by
      simpa using ((hasDerivAt_id r).pow 2).const_add 1
    have h2 := (h1.sqrt (by positivity)).sub_const 1
    refine h2.congr_deriv ?_
    have hs : Real.sqrt (1 + r ^ 2) ≠ 0 := by positivity
    dsimp only [ϕ']
    field_simp [hs]
  have hϕ'_der : ∀ r : ℝ, HasDerivAt ϕ' (ϕ'' r) r := fun r ↦ by
    have hs_pos : 0 < 1 + r ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.mpr hs_pos
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * r) r := by
      simpa using ((hasDerivAt_id r).pow 2).const_add 1
    have hsq := h1.sqrt hs_pos.ne'
    have hid : HasDerivAt (fun y : ℝ ↦ y) 1 r := hasDerivAt_id r
    have hdiv := hid.div hsq hsq_pos.ne'
    refine hdiv.congr_deriv ?_
    dsimp only [ϕ'']
    have hsq2 : (Real.sqrt (1 + r ^ 2)) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt hs_pos.le
    field_simp [hsq_pos.ne', hs_pos.ne']
    rw [hsq2]
    ring
  have hf_eq : ∀ x : Euc 1, witnessHam7 x = fun p ↦ ϕ (coord0L p) := fun x ↦ by
    funext p; rw [witnessHam7, coord0L_apply]
  have hfd_eq : ∀ x p : Euc 1, fderiv ℝ (witnessHam7 x) p = ϕ' (coord0L p) • coord0L :=
    fun x p ↦ by
      rw [hf_eq x]
      have hd : HasFDerivAt (fun q ↦ ϕ (coord0L q)) (ϕ' (coord0L p) • coord0L) p :=
        (hϕ_der (coord0L p)).comp_hasFDerivAt p coord0L.hasFDerivAt
      exact hd.fderiv
  have hfd2_eq : ∀ x p : Euc 1,
      fderiv ℝ (fun q ↦ fderiv ℝ (witnessHam7 x) q) p =
        ContinuousLinearMap.smulRight (ϕ'' (coord0L p) • coord0L) coord0L := fun x p ↦ by
    have hfun : (fun q ↦ fderiv ℝ (witnessHam7 x) q) = fun q ↦ ϕ' (coord0L q) • coord0L :=
      funext (hfd_eq x)
    rw [hfun]
    have hsc : HasFDerivAt (fun q ↦ ϕ' (coord0L q)) (ϕ'' (coord0L p) • coord0L) p :=
      (hϕ'_der (coord0L p)).comp_hasFDerivAt p coord0L.hasFDerivAt
    exact (hsc.smul_const coord0L).fderiv
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hf_eq x]
    have h1 : ContDiff ℝ 2 (fun p : Euc 1 ↦ 1 + (coord0L p) ^ 2) :=
      contDiff_const.add ((coord0L.contDiff).pow 2)
    exact (h1.sqrt fun _ ↦ by positivity).sub contDiff_const
  · have hcomp : (fun q : Euc 1 × Euc 1 ↦ witnessHam7 q.1 q.2) =
        fun q ↦ ϕ (coord0L q.2) := by
      funext q; rw [witnessHam7, coord0L_apply]
    rw [hcomp]
    exact ((continuous_const.add ((coord0L.continuous.comp continuous_snd).pow 2)).sqrt).sub
      continuous_const
  · have hgp : (fun q : Euc 1 × Euc 1 ↦ gradP witnessHam7 q.1 q.2) =
        fun q ↦ covectorToEucL 1 (ϕ' (coord0L q.2) • coord0L) := by
      funext q
      rw [gradP_def, hfd_eq q.1 q.2]
    rw [hgp]
    have hϕ'_cont : Continuous ϕ' :=
      continuous_id.div (continuous_const.add (continuous_id.pow 2)).sqrt
        fun r ↦ by positivity
    exact (covectorToEucL 1).continuous.comp
      ((hϕ'_cont.comp (coord0L.continuous.comp continuous_snd)).smul continuous_const)
  · intro x p
    rw [gradP_def, norm_covectorToEucL, hfd_eq x p, norm_smul]
    have hϕ'1 : ‖ϕ' (coord0L p)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
      refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    exact (mul_le_mul hϕ'1 norm_coord0L_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro x p
    rw [hessPP_def, hfd2_eq x p, ContinuousLinearMap.norm_smulRight_apply]
    have hϕ''1 : ‖ϕ'' (coord0L p)‖ ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 1 + (coord0L p) ^ 2 := by linarith [sq_nonneg (coord0L p)]
      have hs1 : 1 ≤ Real.sqrt (1 + (coord0L p) ^ 2) := Real.one_le_sqrt.mpr h1
      have hpos : 0 < (1 + (coord0L p) ^ 2) * Real.sqrt (1 + (coord0L p) ^ 2) := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_one, abs_of_pos hpos]
      exact div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le h1 hs1) hpos.le
    calc ‖ϕ'' (coord0L p) • coord0L‖ * ‖coord0L‖
        ≤ (‖ϕ'' (coord0L p)‖ * ‖coord0L‖) * ‖coord0L‖ :=
          mul_le_mul_of_nonneg_right (by rw [norm_smul]) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hϕ''1 norm_coord0L_le (norm_nonneg _) zero_le_one)
          norm_coord0L_le (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num

private lemma witness_sin_smoothPeriodic (a : ℝ) :
    SmoothPeriodic 1 1 (fun (x : Euc 1) (t : ℝ) ↦ a * t * Real.sin (x 0)) := by
  let v : Euc 1 → ℝ → ℝ := fun x t ↦ a * t * Real.sin (x 0)
  have ht_der : ∀ x t, HasDerivAt (fun s : ℝ ↦ v x s) (a * Real.sin (x 0)) t := fun x t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (a * Real.sin (x 0)) * s) (a * Real.sin (x 0)) t := by
      simpa using (hasDerivAt_id t).const_mul (a * Real.sin (x 0))
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [v]
    ring
  have hgrad_eq : ∀ x t,
      fderiv ℝ (fun y ↦ v y t) x = (a * t * Real.cos (x 0)) • coord0L := fun x t ↦ by
    have hs := (Real.hasDerivAt_sin (coord0L x)).comp_hasFDerivAt x coord0L.hasFDerivAt
    have hmul := hs.const_mul (a * t)
    have hfun : (fun y ↦ (a * t) * (Real.sin ∘ coord0L) y) = fun y ↦ v y t := by
      funext y; simp [v, coord0L_apply]
    have hfd := hmul.fderiv
    rw [hfun, coord0L_apply, smul_smul] at hfd
    exact hfd
  have hhess_eq : ∀ x t,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z t) y (EuclideanSpace.single 0 1)) x
        (EuclideanSpace.single 0 1) =
        -(a * t * Real.sin (x 0)) := fun x t ↦ by
    have h1 : (fun y ↦ fderiv ℝ (fun z ↦ v z t) y (EuclideanSpace.single 0 1)) =
        fun y ↦ a * t * Real.cos (coord0L y) := by
      funext y
      rw [hgrad_eq y t, _root_.smul_apply, coord0L_apply, smul_eq_mul, coord0L_apply]
      simp
    rw [h1]
    have hcos :=
      ((Real.hasDerivAt_cos (coord0L x)).comp_hasFDerivAt x coord0L.hasFDerivAt).const_mul
      (a * t)
    have hfun2 : (fun y ↦ (a * t) * (Real.cos ∘ coord0L) y) =
        fun y ↦ a * t * Real.cos (coord0L y) := by
      funext y; simp
    have hcfd := hcos.fderiv
    rw [hfun2] at hcfd
    rw [hcfd, _root_.smul_apply, _root_.smul_apply, coord0L_apply, coord0L_apply,
      smul_eq_mul, smul_eq_mul]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [IsPeriodic2Pi_iff]
    intro x i
    rw [Fin.eq_zero i]
    simp [PiLp.add_apply, PiLp.smul_apply, Real.sin_add_two_pi]
  · have heq_cont : (fun q : Euc 1 × ℝ ↦ v q.1 q.2) =
        fun q ↦ (a * q.2) * Real.sin (coord0L q.1) := by
      funext q; simp [v, coord0L_apply]
    rw [heq_cont]
    exact (continuous_const.mul continuous_snd).mul
      (Real.continuous_sin.comp (coord0L.continuous.comp continuous_fst))
  · intro x t
    rw [timeDerivAt_def, (ht_der x t).deriv]
    exact ht_der x t
  · have htd : (fun q : Euc 1 × ℝ ↦ timeDerivAt v q.1 q.2) =
        fun q ↦ a * Real.sin (coord0L q.1) := by
      funext q
      rw [timeDerivAt_def, (ht_der q.1 q.2).deriv, coord0L_apply]
    rw [htd]
    exact continuous_const.mul (Real.continuous_sin.comp (coord0L.continuous.comp continuous_fst))
  · intro t
    have hfun : (fun y : Euc 1 ↦ v y t) = fun y ↦ (a * t) * Real.sin (coord0L y) := by
      funext y; simp [v, coord0L_apply]
    rw [hfun]
    exact contDiff_const.mul (Real.contDiff_sin.comp coord0L.contDiff)
  · have hgr : (fun q : Euc 1 × ℝ ↦ spatialGrad v q.1 q.2) =
        fun q ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ a * q.2 * Real.cos (coord0L q.1) := by
      funext q
      ext i
      fin_cases i
      rw [spatialGrad_apply, hgrad_eq q.1 q.2, _root_.smul_apply, coord0L_apply, smul_eq_mul]
      simp [coord0L_apply]
    rw [hgr]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp <| continuous_pi fun _ ↦
      (continuous_const.mul continuous_snd).mul
        (Real.continuous_cos.comp (coord0L.continuous.comp continuous_fst))
  · intro i
    rw [Fin.eq_zero i]
    have hhd : (fun q : Euc 1 × ℝ ↦
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z q.2) y (EuclideanSpace.single 0 1)) q.1
          (EuclideanSpace.single 0 1)) =
        fun q ↦ -(a * q.2 * Real.sin (coord0L q.1)) := by
      funext q
      simpa [coord0L_apply] using hhess_eq q.1 q.2
    have hhd' : (fun q : Euc 1 × ℝ ↦
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a * q.2 * Real.sin (z 0)) y
          (EuclideanSpace.single 0 1)) q.1 (EuclideanSpace.single 0 1)) =
        fun q ↦ -(a * q.2 * Real.sin (coord0L q.1)) := hhd
    rw [hhd']
    exact ((continuous_const.mul continuous_snd).mul
      (Real.continuous_sin.comp (coord0L.continuous.comp continuous_fst))).neg

private lemma witness_zero_smoothPeriodic :
    SmoothPeriodic 1 1 (fun (_ : Euc 1) (_ : ℝ) ↦ (0 : ℝ)) where
  periodic _ := by
    rw [IsPeriodic2Pi_iff]
    intro _ _
    rfl
  cont := continuous_const
  hasDerivAt_time _ t := by
    rw [timeDerivAt_def, deriv_const]
    exact hasDerivAt_const t (0 : ℝ)
  cont_timeDeriv := by
    simp_rw [timeDerivAt_def, deriv_const]
    exact continuous_const
  spatial_contDiff _ := contDiff_const
  cont_grad := by
    have heq : (fun q : Euc 1 × ℝ ↦
        spatialGrad (fun (_ : Euc 1) (_ : ℝ) ↦ (0 : ℝ)) q.1 q.2) = fun _ ↦ 0 := by
      funext q
      rw [spatialGrad_def]
      ext i
      simp
    rw [heq]
    exact continuous_const
  cont_hess_diag i := by
    have heq : (fun q : Euc 1 × ℝ ↦
        fderiv ℝ (fun y ↦ fderiv ℝ (fun (_ : Euc 1) ↦ (0 : ℝ)) y (EuclideanSpace.single i 1)) q.1
          (EuclideanSpace.single i 1)) = fun _ ↦ 0 := by
      funext q
      simp
    rw [heq]
    exact continuous_const

private lemma torusMeasure_one_eq_intervalIntegral (f : (Fin 1 → ℝ) → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂(torusMeasure 1) = ∫ r in (0 : ℝ)..(2 * Real.pi), f (fun _ ↦ r) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0
  have hmp : MeasurePreserving e (torusMeasure 1)
      (torus1D.prod (Measure.pi fun _ : Fin 0 ↦ torus1D)) := by
    rw [torusMeasure_def]
    exact measurePreserving_piFinSuccAbove (fun _ : Fin 1 ↦ torus1D) 0
  let g : ℝ × (Fin 0 → ℝ) → ℝ := fun p ↦ f (e.symm p)
  have hf_eq : f = fun x ↦ g (e x) := by funext x; simp [g]
  have hg_int : Integrable g (torus1D.prod (Measure.pi fun _ : Fin 0 ↦ torus1D)) := by
    change Integrable (f ∘ ⇑e.symm) _
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (integrable_torusMeasure_of_continuous hf)
  conv_lhs => rw [hf_eq]
  rw [hmp.integral_comp' g, MeasureTheory.integral_prod_symm g hg_int]
  have h1 : ∀ y : Fin 0 → ℝ, ∫ r, g (r, y) ∂torus1D =
      ∫ r in (0 : ℝ)..(2 * Real.pi), f (fun _ ↦ r) := fun y ↦ by
    have hfun : (fun r : ℝ ↦ g (r, y)) = fun r ↦ f (fun _ ↦ r) := by
      funext r
      dsimp only [g]
      congr 1
      ext i
      fin_cases i
      rfl
    rw [hfun, torus1D_def, intervalIntegral.integral_of_le (by positivity),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  simp_rw [h1, integral_const]
  have hmu : (Measure.pi fun _ : Fin 0 ↦ torus1D) Set.univ = 1 := by
    rw [Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty]
  rw [Measure.real_def, hmu, ENNReal.toReal_one, one_smul]

private lemma witness_sin_torusL2Sq_pos :
    0 < torusL2Sq 1 (fun x : Euc 1 ↦ Real.sin (x 0)) := by
  rw [torusL2Sq_def]
  have h0 : Continuous (fun x : Fin 1 → ℝ ↦ Real.sin (coord0L (toEuc x))) :=
    Real.continuous_sin.comp (coord0L.continuous.comp (continuous_toEuc 1))
  have hint_eq : (∫ x : Fin 1 → ℝ, (Real.sin (toEuc x 0)) ^ 2 ∂(torusMeasure 1)) =
      ∫ x : Fin 1 → ℝ, ((fun a : ℝ ↦ a ^ 2) ∘ fun y ↦ Real.sin (coord0L (toEuc y))) x
        ∂(torusMeasure 1) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [coord0L_apply]
  rw [hint_eq, torusMeasure_one_eq_intervalIntegral _ ((continuous_pow 2).comp h0)]
  have hsub : ∫ r in (Real.pi / 6)..(Real.pi / 2), (Real.sin r) ^ 2 ≤
      ∫ r in (0 : ℝ)..(2 * Real.pi),
        ((fun a : ℝ ↦ a ^ 2) ∘ fun y ↦ Real.sin (coord0L (toEuc y))) (fun _ ↦ r) := by
    have hfun :
        (fun r : ℝ ↦
          ((fun a : ℝ ↦ a ^ 2) ∘ fun y ↦ Real.sin (coord0L (toEuc y))) (fun _ ↦ r)) =
        fun r ↦ (Real.sin r) ^ 2 := by
      funext r; simp [coord0L_apply]
    rw [hfun]
    exact intervalIntegral.integral_mono_interval (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (((Real.continuous_sin.pow 2)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  have hlb : (1 / 4 : ℝ) * (Real.pi / 2 - Real.pi / 6) ≤
      ∫ r in (Real.pi / 6)..(Real.pi / 2), (Real.sin r) ^ 2 := by
    have hpt : ∀ r ∈ Set.Icc (Real.pi / 6) (Real.pi / 2), (1 / 4 : ℝ) ≤ (Real.sin r) ^ 2 := by
      intro r hr
      have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin r := by
        rw [← Real.cos_pi_div_two_sub r, ← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hr.2) (by linarith [Real.pi_pos])
          (by linarith [hr.1])
      nlinarith
    have h1 := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      intervalIntegrable_const ((Real.continuous_sin.pow 2).intervalIntegrable (μ := volume) _ _)
      hpt
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
  have hpos : 0 < (1 / 4 : ℝ) * (Real.pi / 2 - Real.pi / 6) := by linarith [Real.pi_pos]
  exact hpos.trans_le (hlb.trans hsub)

/-- Unconditional non-degenerate joint-hypothesis witness for Section 7 (Theorem 7.4):
uses `witnessHam7(x, p) = √(1 + p₀²) - 1` (`M₁ = M₂ = 1`) on `𝕋¹ × [0, 1]`, exact solution
`u = 0`, initial datum `g = 0`, `û(x, t) = t sin(x₀)`, `h(x, t) = -(1/2) t sin(x₀)`, verifying
every hypothesis of `theorem_7_4_pinn_aposteriori` and `pinn_calibration_ratio_le`, with strict
non-degeneracy `0 < energyNorm` and `0 < pinnCertificate`. -/
private lemma witness_cos4_torus_pos :
    0 < ∫ x : Fin 1 → ℝ, (Real.cos (toEuc x 0)) ^ 4 ∂(torusMeasure 1) := by
  have h0 : Continuous (fun x : Fin 1 → ℝ ↦ Real.cos (coord0L (toEuc x))) :=
    Real.continuous_cos.comp (coord0L.continuous.comp (continuous_toEuc 1))
  have hint_eq : (∫ x : Fin 1 → ℝ, (Real.cos (toEuc x 0)) ^ 4 ∂(torusMeasure 1)) =
      ∫ x : Fin 1 → ℝ, ((fun a : ℝ ↦ a ^ 4) ∘ fun y ↦ Real.cos (coord0L (toEuc y))) x
        ∂(torusMeasure 1) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [coord0L_apply]
  rw [hint_eq, torusMeasure_one_eq_intervalIntegral _ ((continuous_pow 4).comp h0)]
  have hsub : ∫ r in (0 : ℝ)..(Real.pi / 3), (Real.cos r) ^ 4 ≤
      ∫ r in (0 : ℝ)..(2 * Real.pi),
        ((fun a : ℝ ↦ a ^ 4) ∘ fun y ↦ Real.cos (coord0L (toEuc y))) (fun _ ↦ r) := by
    have hfun :
        (fun r : ℝ ↦
          ((fun a : ℝ ↦ a ^ 4) ∘ fun y ↦ Real.cos (coord0L (toEuc y))) (fun _ ↦ r)) =
        fun r ↦ (Real.cos r) ^ 4 := by
      funext r; simp [coord0L_apply]
    rw [hfun]
    exact intervalIntegral.integral_mono_interval (le_refl 0) (by positivity)
      (by linarith [Real.pi_pos]) (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (((Real.continuous_cos.pow 4)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  have hlb : (1 / 16 : ℝ) * (Real.pi / 3 - 0) ≤
      ∫ r in (0 : ℝ)..(Real.pi / 3), (Real.cos r) ^ 4 := by
    have hpt : ∀ r ∈ Set.Icc (0 : ℝ) (Real.pi / 3), (1 / 16 : ℝ) ≤ (Real.cos r) ^ 4 := by
      intro r hr
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos r := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hr.1 (by linarith [Real.pi_pos]) hr.2
      have hsq : (1 / 4 : ℝ) ≤ (Real.cos r) ^ 2 := by nlinarith
      nlinarith
    have h1 := intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
      ((Real.continuous_cos.pow 4).intervalIntegrable (μ := volume) 0 (Real.pi / 3)) hpt
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
  have hpos : 0 < (1 / 16 : ℝ) * (Real.pi / 3 - 0) := by linarith [Real.pi_pos]
  exact hpos.trans_le (hlb.trans hsub)

theorem witness_section_7 :
    ∃ (u uHat h : Euc 1 → ℝ → ℝ) (g : Euc 1 → ℝ),
      PinnHamBound witnessHam7 1 1 ∧
      SmoothPeriodic 1 1 u ∧
      SmoothPeriodic 1 1 uHat ∧
      SmoothPeriodic 1 1 h ∧
      (∀ x : Euc 1, u x 0 = g x) ∧
      (∀ x : Euc 1, uHat x 0 = g x) ∧
      (∀ x : Euc 1, h x 0 = 0) ∧
      (∀ x : Euc 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, pinnResidual witnessHam7 u x t = 0) ∧
      0 < energyNorm 1 1 (fun x t ↦ (uHat x t + h x t) - u x t) ∧
      0 < pinnCertificate witnessHam7 1 1 uHat h ∧
      energyNorm 1 1 (fun x t ↦ (uHat x t + h x t) - u x t) ≤
        pinnEnergyConst 1 1 * pinnCertificate witnessHam7 1 1 uHat h ∧
      energyNorm 1 1 (fun x t ↦ (uHat x t + h x t) - u x t) /
          pinnCertificate witnessHam7 1 1 uHat h ≤
        pinnEnergyConst 1 1 := by
  let u : Euc 1 → ℝ → ℝ := fun _ _ ↦ 0
  let g : Euc 1 → ℝ := fun _ ↦ 0
  let uHat : Euc 1 → ℝ → ℝ := fun x t ↦ (1 : ℝ) * t * Real.sin (x 0)
  let h : Euc 1 → ℝ → ℝ := fun x t ↦ (-(1 / 2 : ℝ)) * t * Real.sin (x 0)
  have hu : SmoothPeriodic 1 1 u := witness_zero_smoothPeriodic
  have huHat : SmoothPeriodic 1 1 uHat := witness_sin_smoothPeriodic 1
  have hh : SmoothPeriodic 1 1 h := witness_sin_smoothPeriodic (-(1 / 2))
  have hu_init : ∀ x : Euc 1, u x 0 = g x := fun _ ↦ rfl
  have huHat_init : ∀ x : Euc 1, uHat x 0 = g x := fun x ↦ by simp [uHat, g]
  have hh_init : ∀ x : Euc 1, h x 0 = 0 := fun x ↦ by simp [h]
  have hu_pde : ∀ x : Euc 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, pinnResidual witnessHam7 u x t = 0 :=
    fun x t _ ↦ by
      have hg0 : spatialGrad u x t = 0 := by
        ext i; rw [spatialGrad_apply]; simp [u]
      have hl0 : spatialLapl u x t = 0 := by
        rw [spatialLapl_def]
        simp [u]
      have ht0 : timeDerivAt u x t = 0 := by
        rw [timeDerivAt_def]
        simp [u]
      rw [pinnResidual, ht0, hg0, hl0]
      simp [witnessHam7]
  have hE_pos : 0 < energyNorm 1 1 (fun x t ↦ (uHat x t + h x t) - u x t) := by
    let z : Euc 1 → ℝ → ℝ := fun x t ↦ (uHat x t + h x t) - u x t
    have hz_sm : SmoothPeriodic 1 1 z := (huHat.add hh).sub hu
    have hcont_E : Continuous (fun t ↦ torusL2Sq 1 (fun x ↦ z x t)) :=
      continuous_torusL2Sq hz_sm.cont
    have hbdd : BddAbove ((fun t ↦ torusL2Sq 1 (fun x ↦ z x t)) '' Set.Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image hcont_E).bddAbove
    have hz1_eq : (fun x : Fin 1 → ℝ ↦ (z (toEuc x) 1) ^ 2) =
        fun x ↦ (1 / 4 : ℝ) * (Real.sin (toEuc x 0)) ^ 2 := by
      funext x; dsimp only [z, uHat, h, u]; ring
    have hz1_pos : 0 < torusL2Sq 1 (fun x ↦ z x 1) := by
      have hsin_pos : 0 < ∫ x : Fin 1 → ℝ, (Real.sin (toEuc x 0)) ^ 2 ∂(torusMeasure 1) := by
        simpa only [torusL2Sq_def] using witness_sin_torusL2Sq_pos
      rw [torusL2Sq_def, hz1_eq, integral_const_mul]
      exact mul_pos (by norm_num) hsin_pos
    have hsSup_pos : 0 < sSup ((fun t ↦ torusL2Sq 1 (fun x ↦ z x t)) '' Set.Icc (0 : ℝ) 1) :=
      hz1_pos.trans_le (le_csSup hbdd ⟨1, ⟨zero_le_one, le_refl 1⟩, rfl⟩)
    have hG_nn : 0 ≤ ∫ t in (0 : ℝ)..1, torusGradL2Sq 1 (fun x ↦ z x t) :=
      intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun _ _ ↦ torusGradL2Sq_nonneg _
    rw [energyNorm_def, energyNormSq_def]
    exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hsSup_pos hG_nn)
  have hC_pos : 0 < pinnCertificate witnessHam7 1 1 uHat h := by
    have hh_grad : ∀ x t,
        ‖spatialGrad h x t‖ ^ 2 = (1 / 4 : ℝ) * t ^ 2 * (Real.cos (x 0)) ^ 2 := fun x t ↦ by
      have hfd : fderiv ℝ (fun y ↦ h y t) x = (-(1 / 2 : ℝ) * t * Real.cos (x 0)) • coord0L := by
        have hs := (Real.hasDerivAt_sin (coord0L x)).comp_hasFDerivAt x coord0L.hasFDerivAt
        have hmul := hs.const_mul (-(1 / 2 : ℝ) * t)
        have hfun : (fun y ↦ (-(1 / 2 : ℝ) * t) * (Real.sin ∘ coord0L) y) =
            fun y ↦ h y t := by
          funext y; simp [h, coord0L_apply]
        have hf := hmul.fderiv
        rw [hfun, coord0L_apply, smul_smul] at hf
        exact hf
      rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        spatialGrad_apply, hfd, _root_.smul_apply, coord0L_apply, smul_eq_mul, Real.norm_eq_abs,
        sq_abs]
      simp only [PiLp.single_apply, mul_one, ite_true]
      ring
    have hC4 : (0 : ℝ) < ∫ x : Fin 1 → ℝ, (Real.cos (toEuc x 0)) ^ 4 ∂(torusMeasure 1) :=
      witness_cos4_torus_pos
    have hslab_pos : 0 < slabL2Sq 1 1 (fun x t ↦ ‖spatialGrad h x t‖ ^ 2) := by
      have hslice : ∀ t : ℝ, torusL2Sq 1 (fun x ↦ ‖spatialGrad h x t‖ ^ 2) =
          ((1 / 16 : ℝ) * t ^ 4) *
            ∫ x : Fin 1 → ℝ, (Real.cos (toEuc x 0)) ^ 4 ∂(torusMeasure 1) := fun t ↦ by
        have hpt : (fun x : Fin 1 → ℝ ↦ (‖spatialGrad h (toEuc x) t‖ ^ 2) ^ 2) =
            fun x ↦ ((1 / 16 : ℝ) * t ^ 4) * (Real.cos (toEuc x 0)) ^ 4 := by
          funext x; rw [hh_grad]; ring
        rw [torusL2Sq_def, hpt, integral_const_mul]
      have heq_int : slabL2Sq 1 1 (fun x t ↦ ‖spatialGrad h x t‖ ^ 2) =
          (∫ t in (0 : ℝ)..1, (1 / 16 : ℝ) * t ^ 4) *
            ∫ x : Fin 1 → ℝ, (Real.cos (toEuc x 0)) ^ 4 ∂(torusMeasure 1) := by
        rw [slabL2Sq_def]
        simp_rw [hslice]
        exact intervalIntegral.integral_mul_const _ _
      have ht_pos : 0 < ∫ t in (0 : ℝ)..1, (1 / 16 : ℝ) * t ^ 4 := by
        have ht_int : IntervalIntegrable (fun t : ℝ ↦ (1 / 16 : ℝ) * t ^ 4) volume 0 1 :=
          (continuous_const.mul
            ((continuous_id : Continuous (fun t : ℝ ↦ t)).pow 4)).intervalIntegrable
            (μ := volume) 0 1
        have hsub : ∫ t in (1 / 2 : ℝ)..1, (1 / 16 : ℝ) * t ^ 4 ≤
            ∫ t in (0 : ℝ)..1, (1 / 16 : ℝ) * t ^ 4 :=
          intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (le_refl 1)
            (Filter.Eventually.of_forall fun (t : ℝ) ↦ by positivity) ht_int
        have hlb : (1 / 256 : ℝ) * (1 - 1 / 2) ≤ ∫ t in (1 / 2 : ℝ)..1, (1 / 16 : ℝ) * t ^ 4 := by
          have h1 := intervalIntegral.integral_mono_on (μ := volume)
            (a := (1 / 2 : ℝ)) (b := 1) (f := fun _ : ℝ ↦ (1 / 256 : ℝ))
            (g := fun t : ℝ ↦ (1 / 16 : ℝ) * t ^ 4) (by norm_num) intervalIntegrable_const
            (ht_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) Set.right_mem_uIcc))
            fun t ht ↦ by
              have ht0 : (1 / 2 : ℝ) ≤ t := ht.1
              have hsq : (1 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
              have h16 : (1 / 16 : ℝ) ≤ t ^ 4 := by nlinarith
              linarith
          simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
        have hpos : 0 < (1 / 256 : ℝ) * (1 - 1 / 2) := by positivity
        exact hpos.trans_le (hlb.trans hsub)
      rw [heq_int]
      exact mul_pos ht_pos hC4
    have hnorm_pos : 0 < slabL2Norm 1 1 (fun x t ↦ ‖spatialGrad h x t‖ ^ 2) := by
      rw [slabL2Norm_def]
      exact Real.sqrt_pos.mpr hslab_pos
    have hlin_nn : 0 ≤ slabL2Norm 1 1 (pinnLinearResidual witnessHam7 uHat h) :=
      slabL2Norm_nonneg _ _
    dsimp only [pinnCertificate]
    linarith only [hnorm_pos, hlin_nn]
  have hcert := theorem_7_4_pinn_aposteriori zero_le_one witnessHam7_bound hu huHat hh
    hu_init huHat_init hh_init hu_pde
  have hrat := pinn_calibration_ratio_le zero_le_one witnessHam7_bound hu huHat hh
    hu_init huHat_init hh_init hu_pde hC_pos
  exact ⟨u, uHat, h, g, witnessHam7_bound, hu, huHat, hh, hu_init, huHat_init, hh_init,
    hu_pde, hE_pos, hC_pos, hcert, hrat⟩

end WitnessSection7

end Papers.arxiv_2611_15678
