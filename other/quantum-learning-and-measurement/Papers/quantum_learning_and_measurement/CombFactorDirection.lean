/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.CombFactorVariance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Real Hermitian directions of the response

Testing with a scalar trial times a Hermitian matrix gives precisely the
quadratic bound required by the variance argument. The scalar multiplier
is chosen once per direction using compactness of the boundary.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Polynomial Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder Topology

variable {I : Type} [Fintype I] [DecidableEq I] {κ c : ℝ}

theorem FrequencyTrial.const_mul {u : ℝ → ℂ} (hu : FrequencyTrial u) (a : ℂ) :
    FrequencyTrial (fun x => a * u x) := by
  obtain ⟨p, q, hd, hq, he⟩ := hu
  refine ⟨C a * p, q, (Nat.add_le_add_right (natDegree_C_mul_le _ _) 2).trans hd,
    hq, fun x => ?_⟩
  simp only [he, eval_mul, eval_C, mul_div_assoc]

omit [Fintype I] [DecidableEq I] in
theorem directional_admissible {u : ℝ → ℂ} (hu : FrequencyTrial u)
    (δ : ℝ) (T : Matrix I I ℂ) :
    Admissible (fun x => ((δ : ℂ) * u x) • T) := by
  intro i j
  convert! hu.const_mul ((δ : ℂ) * T i j) using 1
  funext x
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq I] in
theorem hermitian_trace {T J : Matrix I I ℂ} (ht : T.IsHermitian) (hj : J.IsHermitian) :
    (trace (T * J)).im = 0 := by
  have h := trace_conjTranspose (T * J)
  rw [conjTranspose_mul, ht.eq, hj.eq, trace_mul_comm J, Complex.star_def] at h
  have h' := congrArg Complex.im h
  rw [Complex.conj_im] at h'
  linarith

theorem directional_point {T J : Matrix I I ℂ} (ht : T.IsHermitian)
    (hj : J.IsHermitian) (c : ℝ) (u : ℂ) :
    dualPoint ((c : ℂ) • (1 : Matrix I I ℂ)) J (u • T) =
      c * (2 * u.re * (trace (T * J)).re - ‖u‖^2 * (trace (T * J * T)).re) := by
  rw [dualPoint, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    trace_sub, trace_add, conjTranspose_smul, ht.eq, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.mul_conj, trace_smul, trace_smul, trace_smul, trace_mul_comm J T]
  simp only [smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.normSq_eq_norm_sq,
    hermitian_trace ht hj]
  ring

/-- `direction` is given by `(trace (T * J z)).re`. -/
def direction (T : Matrix I I ℂ) (J : ℂ → Matrix I I ℂ) (z : ℂ) : ℝ :=
  (trace (T * J z)).re

omit [DecidableEq I] in
theorem direction_continuous (T : Matrix I I ℂ) {J : ℂ → Matrix I I ℂ}
    (hc : ContinuousOn J boundary) : ContinuousOn (direction T J) boundary := by
  rw [continuousOn_iff_continuous_domRestrict] at hc ⊢
  exact (continuous_const.matrix_mul hc).matrix_trace.re

omit [DecidableEq I] in
theorem direction_bounded (T : Matrix I I ℂ) {J : ℂ → Matrix I I ℂ}
    (hc : ContinuousOn J boundary) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ boundary, (trace (T * J z * T)).re ≤ M := by
  have hm : ContinuousOn (fun z => (trace (T * J z * T)).re) boundary := by
    rw [continuousOn_iff_continuous_domRestrict] at hc ⊢
    exact ((continuous_const.matrix_mul hc).matrix_mul continuous_const).matrix_trace.re
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hm
  exact ⟨|M| + 1, by positivity, fun z hz =>
    (le_abs_self _).trans ((hM z hz).trans ((le_abs_self _).trans (le_add_of_nonneg_right
      zero_le_one)))⟩

theorem directional_bound (hk : 0 < κ) (hc : 0 < c)
    {J : ℂ → Matrix I I ℂ} (hj : ContinuousOn J boundary)
    (hs : ∀ z ∈ boundary, (J z).IsHermitian)
    (hb : BddAbove (dualValues κ ((c : ℂ) • (1 : Matrix I I ℂ)) J))
    {T : Matrix I I ℂ} (ht : T.IsHermitian) :
    QuadraticBound κ (direction T J) := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨M, hm, hM⟩ := direction_bounded T hj
  let δ := 1 / (4 * M)
  have hd : 0 < δ := by unfold δ; positivity
  have hdM : δ * (4 * M) = 1 := one_div_mul_cancel (by positivity)
  refine ⟨4 * π * B / (c * δ), fun u hu => ?_⟩
  let F := (c : ℂ) • (1 : Matrix I I ℂ)
  let Z := fun x => ((δ : ℂ) * u x) • T
  let d := fun x => direction T J (cayley κ x)
  have hz : Admissible Z := directional_admissible hu δ T
  have hscore : score κ F J Z ≤ B := hB ⟨Z, hz, rfl⟩
  rw [score, div_le_iff₀ (by positivity : 0 < 2 * π)] at hscore
  have hp : Integrable (fun x => (u x).re * d x) :=
    product_integrable hk (direction_continuous T hj) hu
  have hn := hu.square.1
  have hq := hu.square.2.2
  have hlow : ∀ x,
      c * ((2 * δ) * ((u x).re * d x) - (δ^2 * M) * ‖u x‖^2) ≤
        dualPoint F (J (cayley κ x)) (Z x) := by
    intro x
    have hx := mem_boundary.mpr (cayley_norm hk x)
    dsimp only [Z, F, d, direction]
    rw [directional_point ht (hs _ hx), norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    apply mul_le_mul_of_nonneg_left _ hc.le
    linarith only [mul_le_mul_of_nonneg_left (hM _ hx)
      (mul_nonneg (sq_nonneg δ) (sq_nonneg ‖u x‖))]
  have hI : Integrable (fun x => c * ((2 * δ) * ((u x).re * d x) -
      (δ^2 * M) * ‖u x‖^2)) :=
    ((hp.const_mul (2 * δ)).sub (hn.const_mul (δ^2 * M))).const_mul c
  have hlo := (integral_mono hI (dualPoint_integrable hk hz F hj) hlow).trans hscore
  rw [integral_const_mul, integral_sub (hp.const_mul (2 * δ)) (hn.const_mul (δ^2 * M)),
    integral_const_mul, integral_const_mul, hq] at hlo
  change 4 * (∫ x, (u x).re * d x) ≤ _
  apply (mul_le_mul_iff_left₀ (mul_pos hc hd)).mp
  rw [add_mul, div_mul_cancel₀ _ (mul_pos hc hd).ne']
  have hcoef := congrArg (fun a => c * δ * a * ∫ x, (u x).re^2) hdM
  linarith only [hlo, hcoef]

theorem direction_integrable (hk : 0 < κ) (hc : 0 < c)
    {J : ℂ → Matrix I I ℂ} (hj : ContinuousOn J boundary)
    (hs : ∀ z ∈ boundary, (J z).IsHermitian)
    (hb : BddAbove (dualValues κ ((c : ℂ) • (1 : Matrix I I ℂ)) J))
    {T : Matrix I I ℂ} (ht : T.IsHermitian) :
    Integrable (fun x => (direction T J (cayley κ x) - direction T J 1)^2) :=
  (directional_bound hk hc hj hs hb ht).integrable hk (direction_continuous T hj)

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
