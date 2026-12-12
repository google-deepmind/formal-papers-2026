/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CounterexampleState
public import Papers.arxiv_2611_30220.CounterexampleIntegral
import Papers.arxiv_2611_30220.Subadditivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Failure of quantum strong subadditivity

Proposition 23 of Pratik Patil, *Quantum Subentropy: Subadditivity and Sharp Bounds on
Discrimination Error* (arXiv:2611.30220v1). Adapted from the author's Lean companion.
The determinant identities refer to the joint matrix and its actual partial traces.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.QuantumCounterexample

open Matrix MeasureTheory Set DeterminantComparison Representations
open scoped BigOperators ComplexOrder

private theorem det_mixture {D : Type*} [Fintype D] [DecidableEq D]
    (V : Matrix D Bit ℂ) (t : ℝ) :
    (1 + t • mixture V).det = (1 + (t * (1 / 10 : ℝ)) • (V.conjTranspose * V)).det := by
  simpa only [mixture, smul_smul, Matrix.mul_smul, Matrix.smul_mul] using
    Matrix.det_one_add_mul_comm ((t * (1 / 10 : ℝ)) • V) V.conjTranspose

/-- The determinant of the shifted diagonal matrix is the product of its diagonal entries. -/
theorem det_diag {D : Type*} [Fintype D] [DecidableEq D] (w : D → ℝ) (t : ℝ) :
    (1 + t • diagonal (fun i ↦ (w i : ℂ))).det = ↑(∏ i, (1 + t * w i)) := by
  have h : (1 : Matrix D D ℂ) + t • diagonal (fun i ↦ (w i : ℂ)) =
      diagonal (fun i ↦ ((1+t*w i : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [Complex.real_smul]
    · simp [hij]
  rw [h, Matrix.det_diagonal, Complex.ofReal_prod]

/-- Polynomial identities hold for every real t, including zero. -/
theorem witness_determinants (t : ℝ) :
    (1 + t • state).det = (d0 t : ℂ) ∧ (1 + t • stateB).det = (d0 t : ℂ) ∧
    (1 + t • stateAB).det = (d1 t : ℂ) ∧ (1 + t • stateBC).det = (d2 t : ℂ) := by
  obtain ⟨hab, hb, hbc⟩ := marginal_matrices
  obtain ⟨hX, hY⟩ := signal_grams
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1 + t • mixture labelled).det = _
    rw [det_mixture, hX]
    change (1 + _ • diagonal (fun _ : Bit ↦ ((5 : ℝ) : ℂ))).det = _
    rw [det_diag]
    apply congrArg Complex.ofReal
    simp only [Fin.prod_univ_two, d0]
    ring
  · rw [hb]
    rw [← show ((1/2 : ℝ) : ℂ) = (1/2 : ℂ) by norm_num]
    rw [det_diag]
    apply congrArg Complex.ofReal
    simp only [Fin.prod_univ_two, d0]
    ring
  · rw [hab, det_diag]
    apply congrArg Complex.ofReal
    simp only [abWeight, one_div, mul_ite, Fintype.prod_prod_type, Fin.prod_univ_two, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero, d1]
    ring
  · rw [hbc, det_mixture, hY, Matrix.det_fin_two]
    let c := t * (1 / 10 : ℝ)
    change (1 + c • (5 : ℂ)) * (1 + c • (5 : ℂ)) -
        (0 + c • (4 : ℂ)) * (0 + c • (4 : ℂ)) = _
    norm_num [c, Complex.real_smul, d2]
    ring

/-- Reciprocal determinant combination for the subentropy SSA deficit, before weighting by 1/t². -/
@[expose] def determinantGap (t : ℝ) : ℝ :=
  reciprocalDet t stateB + reciprocalDet t state - reciprocalDet t stateAB - reciprocalDet t stateBC

theorem determinant_gap_eq (t : ℝ) : determinantGap t = gap t := by
  obtain ⟨h, hb, hab, hbc⟩ := witness_determinants t
  simp only [determinantGap, reciprocalDet, h, hb, hab, hbc, Complex.ofReal_re, gap, div_eq_mul_inv]
  ring

/-- The subentropy deficit of the classical-label example in Proposition 23. -/
@[expose] def deficit : ℝ :=
  matrixSubentropy stateAB + matrixSubentropy stateBC - matrixSubentropy stateB -
    matrixSubentropy state

private theorem deficit_eq_integral : deficit = ∫ s in Ioi (0 : ℝ), gap s⁻¹ := by
  have hAB := partialTraceRight_posSemidef state_is_density.1
  have htAB := (trace_partialTraceRight state).trans state_is_density.2
  let e := (Equiv.prodAssoc Bit Bit Bit).symm
  have ht : (state.submatrix e e).trace = state.trace := e.sum_comp (fun i ↦ state i i)
  have hiABC := integrable_subentropy_kernel state_is_density.1 state_is_density.2
  have hiAB : IntegrableOn (subentropyKernel stateAB) (Ioi 0) :=
    integrable_subentropy_kernel hAB htAB
  have hiB : IntegrableOn (subentropyKernel stateB) (Ioi 0) :=
    integrable_subentropy_kernel (partialTraceLeft_posSemidef hAB)
      ((trace_partialTraceLeft stateAB).trans htAB)
  have hiBC : IntegrableOn (subentropyKernel stateBC) (Ioi 0) :=
    integrable_subentropy_kernel (partialTraceLeft_posSemidef (state_is_density.1.submatrix e))
      ((trace_partialTraceLeft (state.submatrix e e)).trans (ht.trans state_is_density.2))
  unfold deficit matrixSubentropy
  rw [← integral_add hiAB hiBC,
    ← integral_sub (f := fun s ↦ subentropyKernel stateAB s + subentropyKernel stateBC s)
      (hiAB.add hiBC) hiB,
    ← integral_sub (f := fun s ↦ subentropyKernel stateAB s + subentropyKernel stateBC s -
      subentropyKernel stateB s) ((hiAB.add hiBC).sub hiB) hiABC]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  change subentropyKernel stateAB s + subentropyKernel stateBC s - subentropyKernel stateB s -
    subentropyKernel state s = gap s⁻¹
  rw [← determinant_gap_eq]
  unfold subentropyKernel determinantGap reciprocalDet
  ring

/-- Proposition 23. The specified classical-label state has the stated negative deficit.
For every positive parameter the reciprocal determinant combination has the displayed
rational form, and the determinant integrand for the deficit is strictly negative. -/
theorem quantum_ssa_counterexample :
    deficit = 2 * Real.log 5 - 256 / 135 * Real.log 2 - 81 / 40 * Real.log 3 + 5 / 18 ∧
    deficit < 0 ∧ ∀ t : ℝ, 0 < t →
      determinantGap t = -(t ^ 2 * (5000 + 2500 * t + 250 * t ^ 2 + 75 * t ^ 3 + 7 * t ^ 4)) /
        (62500 * d0 t * d1 t * d2 t) ∧ determinantGap t < 0 ∧
      determinantIntegrand stateAB t + determinantIntegrand stateBC t -
        determinantIntegrand stateB t - determinantIntegrand state t < 0 := by
  rw [deficit_eq_integral]
  refine ⟨gap_integral.2, ?_, fun t ht ↦ ?_⟩
  · have h := integral_strict_mono_Ioi gap_integral.1 (g := fun _ : ℝ ↦ (0 : ℝ)) (by simp)
      (fun s hs ↦ (gap_formula (inv_pos.mpr hs)).2)
    simpa using h
  · obtain ⟨h, hn⟩ := gap_formula ht
    rw [← determinant_gap_eq] at h hn
    refine ⟨h, hn, ?_⟩
    have he : determinantIntegrand stateAB t + determinantIntegrand stateBC t -
        determinantIntegrand stateB t - determinantIntegrand state t =
        determinantGap t / t ^ 2 := by
      simp only [determinantIntegrand, determinantGap, reciprocalDet, div_eq_mul_inv]
      ring
    rw [he]
    exact div_neg_of_neg_of_pos hn (sq_pos_of_pos ht)

end Papers.arxiv_2611_30220.QuantumCounterexample
