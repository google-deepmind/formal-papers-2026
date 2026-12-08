/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.QuantumSSACounterexample
public import Papers.arxiv_2611_30220.EqualPriorSubentropy
import all Papers.arxiv_2611_30220.EqualPriorSubentropy
import all Papers.arxiv_2611_30220.QuantumSSACounterexample

/-! The individual subentropies and repeated-node evaluation in the proof of Proposition 23. -/
public section
noncomputable section
open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder
namespace Papers.arxiv_2611_30220.QuantumCounterexample
open BinarySpectra Representations ClassicalCurve

private theorem log_ten : Real.log 10 = Real.log 2 + Real.log 5 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

private theorem log_nine : Real.log 9 = 2 * Real.log 3 := by
  have h := Real.log_pow (3 : ℝ) 2
  norm_num at h
  exact h

private theorem spectrum_mixture {D : Type*} [Fintype D] [DecidableEq D]
    (V : Matrix D Bit ℂ) : nonzeroSpectrum (mixture V) =
      nonzeroSpectrum ((1/10 : ℝ) • (V.conjTranspose * V)) := by
  rw [mixture, ← Matrix.smul_mul, nonzeroSpectrum_mul_comm, Matrix.mul_smul]

/-- The nonzero eigenvalues of the state and of its three marginals, with multiplicities. -/
theorem witness_nonzero_spectra :
    nonzeroSpectrum state = {(1/2 : ℂ),1/2} ∧
    nonzeroSpectrum stateB = {(1/2 : ℂ),1/2} ∧
    nonzeroSpectrum stateAB = {(2/5 : ℂ),2/5,1/10,1/10} ∧
    nonzeroSpectrum stateBC = {(9/10 : ℂ),1/10} := by
  obtain ⟨hab, hb, hbc⟩ := marginal_matrices
  rw [hab, hb, hbc]
  have hhalf : nonzeroSpectrum (diagonal (fun _ : Bit ↦ (1/2 : ℂ))) = {1/2,1/2} := by
    norm_num [nonzeroSpectrum, Matrix.charpoly_diagonal, Fin.prod_univ_two,
      Polynomial.roots_mul, Polynomial.X_sub_C_ne_zero, two_nsmul, Multiset.singleton_add,
      Multiset.filter_cons, Multiset.filter_singleton]
  refine ⟨?_, hhalf, ?_, ?_⟩
  · change nonzeroSpectrum (mixture labelled) = _
    rw [spectrum_mixture, signal_grams.1, ← Matrix.diagonal_smul]
    convert hhalf using 1
    congr 2
    ext i
    norm_num [Complex.real_smul]
  · norm_num [nonzeroSpectrum, Matrix.charpoly_diagonal, Fintype.prod_prod_type, Fin.prod_univ_two,
      abWeight, Polynomial.roots_mul, Polynomial.X_sub_C_ne_zero, Multiset.filter_singleton,
      Multiset.cons_swap]
    simp only [← Multiset.singleton_add]
    abel
  · rw [spectrum_mixture, signal_grams.2]
    let G : Matrix Bit Bit ℂ := (1/10 : ℝ) • (fun i j ↦ if i=j then 5 else 4 : Matrix Bit Bit ℂ)
    let L := diagonal ![((9/10 : ℝ) : ℂ),((1/10 : ℝ) : ℂ)]
    have hG : G = !![1/2,2/5;2/5,1/2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [G, Matrix.smul_apply, Complex.real_smul]
    have same : G.charpoly = L.charpoly := by
      rw [hG, Matrix.charpoly_fin_two, Matrix.charpoly_fin_two]
      norm_num [L, Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
    change nonzeroSpectrum G = _
    have h := congrArg (fun f : Polynomial ℂ ↦ f.roots.filter (· ≠ 0)) same
    change nonzeroSpectrum G = nonzeroSpectrum L at h
    rw [h]
    unfold L
    rw [diagonal_pair_spectrum]
    norm_num [Multiset.filter_singleton, Multiset.filter_cons]

/-- The four individual matrix subentropies in the proof of Proposition 23. -/
theorem witness_marginal_values :
    matrixSubentropy stateAB = Real.log 5 - 121/135 * Real.log 2 - 13/18 ∧
    matrixSubentropy stateBC = Real.log 10 - 81/40 * Real.log 3 ∧
    matrixSubentropy stateB = Real.log 2 - 1/2 ∧ matrixSubentropy state = Real.log 2 - 1/2 := by
  have hb : matrixSubentropy stateB = Real.log 2 - 1/2 := by
    rw [marginal_matrices.2.1]
    have hd : (fun _ : Bit ↦ (1 / 2 : ℂ)) = ![((1 - 1/2 : ℝ) : ℂ), ((1/2 : ℝ) : ℂ)] := by
      funext i
      fin_cases i <;> norm_num
    rw [hd, pair_subentropy, phi_half]
  have he : matrixSubentropy state = matrixSubentropy stateB := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    change _ - (((1 + (s⁻¹ : ℝ) • state).det).re)⁻¹ = _ - (((1 + s⁻¹ • stateB).det).re)⁻¹
    rw [(witness_determinants _).1, (witness_determinants _).2.1]
  let p : Bit → ℝ := ![1 - (1/10), 1/10]
  have hdet (t : ℝ) :
      (1 + t • diagonal (fun i ↦ (p i : ℂ))).det = (1 + t • stateBC).det := by
    rw [det_diag, (witness_determinants t).2.2.2]
    apply congrArg Complex.ofReal
    norm_num [p, Fin.prod_univ_two, d2]
    ring
  have hbcDiag : matrixSubentropy stateBC = matrixSubentropy (diagonal (fun i ↦ (p i : ℂ))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    change _ - ((1 + s⁻¹ • stateBC).det).re⁻¹ = _ - _
    rw [← hdet s⁻¹]
  have hpdiag : (fun i ↦ (p i : ℂ)) = ![((1-1/10 : ℝ) : ℂ),((1/10 : ℝ) : ℂ)] := by
    funext i
    fin_cases i <;> rfl
  have hbc : matrixSubentropy stateBC = Real.log 10 - 81/40 * Real.log 3 := by
    rw [hbcDiag, hpdiag, pair_subentropy, binary_curve_log (by norm_num [Set.mem_Ioo])]
    rw [show (1 - 1/10 : ℝ) = 9/10 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one, log_nine]
    ring
  refine ⟨?_, hbc, hb, he.trans hb⟩
  have h := quantum_ssa_counterexample.1
  unfold deficit at h
  rw [hbc, he, hb, log_ten] at h
  linarith

/-- The repeated-spectrum expression with a=2/5, b=1/10 evaluates to the actual Q(AB). -/
theorem repeated_spectrum_marginal_evaluation :
    let a := (2/5 : ℝ)
    let b := (1/10 : ℝ)
    let f := fun z : ℝ ↦ z^4 * Real.log z
    matrixSubentropy stateAB = -(deriv f a + deriv f b)/(a-b)^2 + 2*(f a-f b)/(a-b)^3 := by
  dsimp only
  have df (z : ℝ) (hz : 0 < z) :
      deriv (fun y : ℝ ↦ y^4 * Real.log y) z =
        4 * z^3 * Real.log z + z^4 * z⁻¹ := by
    exact ((hasDerivAt_pow 4 z).mul (Real.hasDerivAt_log hz.ne')).deriv
  rw [witness_marginal_values.1, df _ (by norm_num), df _ (by norm_num),
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one, log_ten]
  ring

end Papers.arxiv_2611_30220.QuantumCounterexample
