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

public import Papers.quantum_learning_and_measurement.CombFactorDual
public import Papers.quantum_learning_and_measurement.CombFactorUniform

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Continuity and linearity of each dual test

The estimates are in the maximum entry norm, hence are independent of
the choice of an equivalent matrix norm in fixed dimension. The response
is only assumed continuous on the circle.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix MeasureTheory Metric Filter Real
open scoped Matrix Matrix.Norms.Elementwise Topology

variable {I : Type} [Fintype I] {κ : ℝ}

/-- Abbreviation for `sphere (0 : ℂ) 1`. -/
abbrev boundary : Set ℂ := sphere (0 : ℂ) 1

theorem mem_boundary {z : ℂ} : z ∈ boundary ↔ ‖z‖ = 1 := by
  simp [boundary]

omit [Fintype I] in
theorem AnalyticMatrix.continuousOn {M : ℂ → Matrix I I ℂ} (hm : AnalyticMatrix M) :
    ContinuousOn M disk := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_matrix (fun i j =>
    continuousOn_iff_continuous_domRestrict.mp (hm i j).continuousOn)

omit [Fintype I] in
theorem Admissible.continuous {Z : ℝ → Matrix I I ℂ} (hz : Admissible Z) (hk : 0 < κ) :
    Continuous Z := by
  obtain ⟨M, hm, rfl⟩ := hz.factor hk
  exact hm.analytic.times_zero.continuousOn.comp_continuous (cayley_continuous hk)
    (cayley_disk hk)

theorem Admissible.norm_bound {Z : ℝ → Matrix I I ℂ} (hz : Admissible Z) (hk : 0 < κ) :
    ∃ C, ∀ x, ‖Z x‖ ≤ C := by
  obtain ⟨M, hm, rfl⟩ := hz.factor hk
  obtain ⟨C, hc⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hm.analytic.times_zero.continuousOn
  exact ⟨C, fun x => hc _ (cayley_disk hk x)⟩

theorem Admissible.norm_integrable {Z : ℝ → Matrix I I ℂ} (hz : Admissible Z) (hk : 0 < κ) :
    Integrable (fun x => ‖Z x‖) := by
  have ht := (hz.continuous hk).norm
  obtain ⟨M, hm, rfl⟩ := hz.factor hk
  obtain ⟨C, hc⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hm.analytic.continuousOn
  apply ((chord_integrable hk).mul_const C).mono' ht.aestronglyMeasurable
  filter_upwards with x
  rw [norm_norm, pullback, norm_smul, norm_pow, chord]
  exact mul_le_mul_of_nonneg_left (hc _ (cayley_disk hk x)) (sq_nonneg _)

theorem norm_product (A B : Matrix I I ℂ) :
    ‖A * B‖ ≤ (Fintype.card I : ℝ) * ‖A‖ * ‖B‖ := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : I, ‖A‖ * ‖B‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul (A.norm_apply_le_norm) (B.norm_apply_le_norm)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem norm_trace_bound (A : Matrix I I ℂ) :
    ‖trace A‖ ≤ (Fintype.card I : ℝ) * ‖A‖ := by
  rw [trace]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : I, ‖A‖ := Finset.sum_le_sum (fun _ _ => A.norm_apply_le_norm)
    _ = _ := by simp

/-- An integrable majorant depending only on the trial and dimension. -/
def envelope (Z : Matrix I I ℂ) : ℝ :=
  (Fintype.card I : ℝ)^3 * (2 * ‖Z‖ + (Fintype.card I : ℝ) * (‖Z‖ * ‖Z‖))

theorem envelope_nonneg (Z : Matrix I I ℂ) : 0 ≤ envelope Z := by
  unfold envelope
  positivity

theorem Admissible.envelope_integrable {Z : ℝ → Matrix I I ℂ}
    (hz : Admissible Z) (hk : 0 < κ) : Integrable (fun x => envelope (Z x)) := by
  obtain ⟨C, hc⟩ := hz.norm_bound hk
  have h := hz.norm_integrable hk
  have h2 : Integrable (fun x => ‖Z x‖ * ‖Z x‖) :=
    h.mul_bdd h.aestronglyMeasurable (c := C) (Eventually.of_forall (fun x => by
      rw [norm_norm]
      exact hc x))
  exact ((h.const_mul 2).add (h2.const_mul _)).const_mul _

theorem dualPoint_bound (F J Z : Matrix I I ℂ) :
    ‖dualPoint F J Z‖ ≤ envelope Z * ‖F‖ * ‖J‖ := by
  let d : ℝ := Fintype.card I
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have ha : ‖Z * J + J * Zᴴ - Z * J * Zᴴ‖ ≤
      d * ‖Z‖ * ‖J‖ + d * ‖J‖ * ‖Z‖ + d * (d * ‖Z‖ * ‖J‖) * ‖Z‖ := by
    apply (norm_sub_le _ _).trans
    refine add_le_add ((norm_add_le _ _).trans (add_le_add (norm_product Z J) ?_)) ?_
    · simpa only [norm_conjTranspose] using norm_product J Zᴴ
    · apply (norm_product _ _).trans
      rw [norm_conjTranspose]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_product _ _) hd)
        (norm_nonneg _)
  rw [dualPoint, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_trace_bound _).trans ?_)
  apply (mul_le_mul_of_nonneg_left (norm_product _ _) hd).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha
    (mul_nonneg hd (norm_nonneg F))) hd).trans
  unfold envelope d
  exact le_of_eq (by ring)

variable {J K : ℂ → Matrix I I ℂ} {Z : ℝ → Matrix I I ℂ}

theorem dualPoint_integrable (hk : 0 < κ) (hz : Admissible Z)
    (F : Matrix I I ℂ) (hj : ContinuousOn J boundary) :
    Integrable (fun x => dualPoint F (J (cayley κ x)) (Z x)) := by
  have hc : Continuous (fun x => J (cayley κ x)) :=
    hj.comp_continuous (cayley_continuous hk) (fun x => mem_boundary.mpr (cayley_norm hk x))
  have ht := hz.continuous hk
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hj
  have hg : Continuous (fun x => dualPoint F (J (cayley κ x)) (Z x)) :=
    (continuous_const.matrix_mul (((ht.matrix_mul hc).add
      (hc.matrix_mul ht.matrix_conjTranspose)).sub
        ((ht.matrix_mul hc).matrix_mul ht.matrix_conjTranspose))).matrix_trace.re
  apply (((hz.envelope_integrable hk).mul_const ‖F‖).mul_const C).mono' hg.aestronglyMeasurable
  filter_upwards with x
  exact (dualPoint_bound _ _ _).trans
    (mul_le_mul_of_nonneg_left (hC _ (mem_boundary.mpr (cayley_norm hk x)))
      (mul_nonneg (envelope_nonneg _) (norm_nonneg _)))

theorem score_bound (hk : 0 < κ) (hz : Admissible Z) (F : Matrix I I ℂ)
    {C : ℝ} (hb : ∀ z ∈ boundary, ‖J z‖ ≤ C) :
    ‖score κ F J Z‖ ≤ ((∫ x, envelope (Z x)) * ‖F‖ / (2 * π)) * C := by
  have h : ‖∫ x, dualPoint F (J (cayley κ x)) (Z x)‖ ≤
      ∫ x, envelope (Z x) * ‖F‖ * C := by
    apply norm_integral_le_of_norm_le (((hz.envelope_integrable hk).mul_const _).mul_const _)
    filter_upwards with x
    exact (dualPoint_bound _ _ _).trans
      (mul_le_mul_of_nonneg_left (hb _ (mem_boundary.mpr (cayley_norm hk x)))
        (mul_nonneg (envelope_nonneg _) (norm_nonneg _)))
  rw [integral_mul_const, integral_mul_const] at h
  rw [score, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * π), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- The score of a fixed trial is a real linear functional of the tester. -/
def scoreLinear (hk : 0 < κ) (hz : Admissible Z) (hj : ContinuousOn J boundary) :
    Matrix I I ℂ →ₗ[ℝ] ℝ where
  toFun F := score κ F J Z
  map_add' F G := by
    have hh (A B : Matrix I I ℂ) :
        dualPoint (F + G) A B = dualPoint F A B + dualPoint G A B := by
      rw [dualPoint, dualPoint, dualPoint, Matrix.add_mul, trace_add, Complex.add_re]
    simp only [score, hh, integral_add (dualPoint_integrable hk hz F hj)
      (dualPoint_integrable hk hz G hj), add_div]
  map_smul' r F := by
    have hh (A B : Matrix I I ℂ) : dualPoint (r • F) A B = r * dualPoint F A B := by
      rw [dualPoint, dualPoint, Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]
    simp only [score, hh, integral_const_mul, RingHom.id_apply, smul_eq_mul, mul_div_assoc]

theorem score_sub (hk : 0 < κ) (hz : Admissible Z) (F : Matrix I I ℂ)
    (hj : ContinuousOn J boundary) (hk' : ContinuousOn K boundary) :
    score κ F J Z - score κ F K Z = score κ F (J - K) Z := by
  have h (A B X : Matrix I I ℂ) : dualPoint F (A - B) X =
      dualPoint F A X - dualPoint F B X := by
    simp only [dualPoint, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, trace_sub,
      trace_add, Complex.sub_re, Complex.add_re]
    ring
  simp only [score, Pi.sub_apply, h, integral_sub (dualPoint_integrable hk hz F hj)
    (dualPoint_integrable hk hz F hk'), sub_div]

theorem score_mix (hk : 0 < κ) (hz : Admissible Z) (F : Matrix I I ℂ)
    (hj : ContinuousOn J boundary) (hk' : ContinuousOn K boundary) (a b : ℝ) :
    score κ F (a • J + b • K) Z = a * score κ F J Z + b * score κ F K Z := by
  have h (A B X : Matrix I I ℂ) : dualPoint F (a • A + b • B) X =
      a * dualPoint F A X + b * dualPoint F B X := by
    simp only [dualPoint, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.smul_mul, trace_sub, trace_add, trace_smul, Complex.smul_re, smul_eq_mul,
      Complex.sub_re, Complex.add_re]
    ring
  simp only [score, Pi.add_apply, Pi.smul_apply, h,
    integral_add ((dualPoint_integrable hk hz F hj).const_mul a)
      ((dualPoint_integrable hk hz F hk').const_mul b), integral_const_mul, add_div,
    mul_div_assoc]

/-- Uniform convergence of the response implies convergence of every
fixed trial's integral despite the infinite length of the real axis. -/
theorem score_tendsto_of_uniform (hk : 0 < κ) (hz : Admissible Z) (F : Matrix I I ℂ)
    (hj : ContinuousOn J boundary) {K : ℕ → ℂ → Matrix I I ℂ}
    (hc : ∀ n, ContinuousOn (K n) boundary)
    (hu : TendstoUniformlyOn K J atTop boundary) :
    Tendsto (fun n => score κ F (K n) Z) atTop (𝓝 (score κ F J Z)) := by
  let C := (∫ x, envelope (Z x)) * ‖F‖ / (2 * π)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < |C| + 1 := by positivity
  let δ := ε / (|C| + 1)
  have hd : 0 < δ := div_pos hε hp
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hd] with n hn
  rw [dist_eq_norm, score_sub hk hz _ (hc n) hj]
  have hδ : ∀ z ∈ boundary, ‖(K n - J) z‖ ≤ δ := fun z hz => by
    simpa only [Pi.sub_apply, dist_eq_norm'] using (hn z hz).le
  apply (score_bound hk hz F hδ).trans_lt
  calc
    C * δ < (|C| + 1) * δ :=
      mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_abs_self C) (by linarith)) hd
    _ = ε := mul_div_cancel₀ ε hp.ne'

/-- The dual lower bound survives uniform limits and converging upper
bounds, without an invertibility assumption on the limiting response. -/
theorem upperBound_limit (hk : 0 < κ) (F : Matrix I I ℂ)
    (hj : ContinuousOn J boundary) {K : ℕ → ℂ → Matrix I I ℂ}
    (hc : ∀ n, ContinuousOn (K n) boundary)
    (hu : TendstoUniformlyOn K J atTop boundary)
    {E : ℕ → ℝ} {e : ℝ} (he : Tendsto E atTop (𝓝 e))
    (hb : ∀ n, E n ∈ upperBounds (dualValues κ F (K n))) :
    e ∈ upperBounds (dualValues κ F J) := by
  rintro _ ⟨Z, hz, rfl⟩
  exact le_of_tendsto_of_tendsto (score_tendsto_of_uniform hk hz F hj hc hu) he
    (Eventually.of_forall fun n => hb n ⟨Z, hz, rfl⟩)

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
