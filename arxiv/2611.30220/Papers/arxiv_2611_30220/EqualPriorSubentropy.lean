/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Papers.arxiv_2611_30220.EqualPriorSpectra
public import Papers.arxiv_2611_30220.SubentropySpectrum

/-! Section 6.2, eq:binary_example, from the exact spectra of the classical
record and the average signal state. -/
public section
noncomputable section
open Matrix Set MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder
namespace Papers.arxiv_2611_30220.BinarySpectra
open Papers.arxiv_2611_30220.ClassicalCurve
open Papers.arxiv_2611_30220.Helstrom
open Measurement Representations
open Papers.arxiv_2611_30220.Pinching
variable {D : Type*} [Fintype D] [DecidableEq D]

/-- A two-dimensional diagonal matrix with real diagonal entries is Hermitian. -/
theorem diagonal_hermitian (a b : ℝ) : (diagonal ![(a : ℂ), (b : ℂ)]).IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  ext i
  fin_cases i <;> simp

/-- The subentropy of the binary diagonal state is the classical error curve. -/
theorem pair_subentropy (u : ℝ) :
    matrixSubentropy (diagonal ![((1 - u : ℝ) : ℂ), (u : ℂ)]) = phi 0 u := by
  have h : ![((1-u:ℝ):ℂ),(u:ℂ)] = fun i => ((![1-u,u] i : ℝ) : ℂ) := by
    funext i; fin_cases i <;> rfl
  rw [h]
  unfold phi classicalSubentropy matrixSubentropy
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  rw [kernel_diagonal _ t ht.ne',kernel_diagonal _ t ht.ne']
  simp [extremalVector,Fin.prod_univ_two,Fintype.prod_option]

/-- At the uniform binary prior the error curve equals the logarithm of two minus one half. -/
theorem phi_half : phi 0 (1 / 2) = Real.log 2 - 1 / 2 := by
  have h := phi_uniform_endpoint 0
  norm_num [uniformError,harmonic_succ,harmonic_zero] at h
  linarith

/-- Conditional subentropy is the uniform binary value minus the binary
curve at (1-s)/2, throughout the closed overlap interval. The equal-prior
Helstrom error is included as in the same display in the paper. -/
theorem equal_prior_conditional_subentropy (v w : D → ℂ) (hv : amplitude v v = 1)
    (hw : amplitude w w = 1) :
    let R := binaryBlocks (1/2) v w
    let s := ‖amplitude v w‖
    conditionalQ R =
      Real.log 2-1/2-phi 0 ((1-s)/2) ∧
    1-guessingProbability R = (1-Real.sqrt (1-s^2))/2 := by
  let R := binaryBlocks (1/2) v w
  let J := jointState R
  let A := ∑ x, R x
  let s := ‖amplitude v w‖
  let u := (1-s)/2
  obtain ⟨hJ,hA⟩ := equal_prior_spectra v w hv hw
  have hhalf : 1-(1/2:ℝ) = 1/2 := by norm_num
  have hplus : 1-u = (1+s)/2 := by dsimp [u]; ring
  have hJpos : J.PosSemidef := by
    have h := joint_factorization v w
    rw [show J = _ from h, Matrix.smul_mul]
    have hc := Complex.zero_le_real.mpr (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    push_cast at hc
    exact (Matrix.posSemidef_self_mul_conjTranspose _).smul hc
  have hApos : A.PosSemidef := (Finset.sum_nonneg fun i _ ↦
    ((purePair_density v w hv hw i).1.smul (halfPrior_nonneg i)).nonneg).posSemidef
  have hj : matrixSubentropy J = phi 0 (1/2) := by
    rw [← pair_subentropy,hhalf]
    apply subentropy_eq_of_nonzeroSpectrum hJpos.isHermitian (diagonal_hermitian _ _)
    rw [diagonal_pair_spectrum]
    rw [show nonzeroSpectrum J = _ from hJ]
    norm_num
    symm
    apply Multiset.filter_eq_self.mpr
    intro z hz
    obtain rfl := Multiset.mem_singleton.mp hz
    norm_num
  have ha : matrixSubentropy A = phi 0 u := by
    rw [← pair_subentropy,hplus]
    apply subentropy_eq_of_nonzeroSpectrum hApos.isHermitian (diagonal_hermitian _ _)
    rw [diagonal_pair_spectrum]
    exact hA
  constructor
  · change matrixSubentropy J-matrixSubentropy A = _
    rw [hj,ha,phi_half]
  · have h := (binary_pure_quadratic_exact (p := 1/2) (by constructor <;> norm_num)
      v w hv hw).2.2
    convert h using 1
    ring_nf

theorem conditional_at_orthogonal (v w : D → ℂ) (hv : amplitude v v = 1)
    (hw : amplitude w w = 1) (h : amplitude v w = 0) :
    conditionalQ (binaryBlocks (1 / 2) v w) = 0 := by
  rw [(equal_prior_conditional_subentropy v w hv hw).1,h,norm_zero,sub_zero,phi_half,sub_self]

theorem conditional_at_unit_overlap (v w : D → ℂ) (hv : amplitude v v = 1)
    (hw : amplitude w w = 1) (h : ‖amplitude v w‖ = 1) :
    conditionalQ (binaryBlocks (1 / 2) v w) =
      Real.log 2 - 1 / 2 := by
  rw [(equal_prior_conditional_subentropy v w hv hw).1,h,sub_self,zero_div,phi_zero,sub_zero]

/-- Every overlap parameter in the unit interval occurs already for two
qubit signals, including the two endpoints. -/
theorem realize_overlap {s : ℝ} (hs : s ∈ Icc 0 1) :
    ∃ v w : Fin 2 → ℂ, amplitude v v = 1 ∧ amplitude w w = 1 ∧ ‖amplitude v w‖ = s := by
  let v : Fin 2 → ℂ := ![1,0]
  let w : Fin 2 → ℂ := ![(s:ℂ),(Real.sqrt (1-s^2):ℂ)]
  have hr := Real.sq_sqrt (show 0 ≤
    1-s^2 by nlinarith [hs.1,hs.2,mul_nonneg hs.1 (sub_nonneg.mpr hs.2)])
  refine ⟨v,w,?_,?_,?_⟩
  · simp [v,amplitude,dotProduct,Fin.sum_univ_two]
  · have h : s*s+Real.sqrt (1-s^2)*Real.sqrt (1-s^2)=1 := by nlinarith
    simpa [w,amplitude,dotProduct,Fin.sum_univ_two] using congrArg Complex.ofReal h
  · simp [v,w,amplitude,dotProduct,Fin.sum_univ_two,abs_of_nonneg hs.1]

/-- The elementary logarithmic form of the binary curve on the open
interval, where the two eigenvalues are positive and distinct. -/
theorem binary_curve_log {u : ℝ} (hu : u ∈ Ioo 0 (1 / 2)) :
    phi 0 u = -((1 - u) ^ 2 * Real.log (1 - u) - u ^ 2 * Real.log u) / (1 - 2 * u) := by
  let p : Fin 2 → ℝ := ![1-u,u]
  have hp (i : Fin 2) : 0 < p i := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, cons_val_zero, sub_pos, p, Fin.mk_one,
      cons_val_one, cons_val_fin_one] <;> linarith [hu.1,hu.2]
  have hs : ∑ i, p i = 1 := by simp [p,Fin.sum_univ_two]
  have hi : Function.Injective p := by
    intro i j h
    have hne : 1-u ≠ u := by linarith [hu.2]
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne h).elim
    · exact (hne h.symm).elim
    · rfl
  have h := matrixSubentropy_diagonal_eq_distinct_formula p hp hs hi
  have hre : (fun i => (p i : ℂ)) = ![((1-u:ℝ):ℂ),(u:ℂ)] := by
    funext i; fin_cases i <;> rfl
  rw [hre,pair_subentropy] at h
  have h₀ : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h₁ : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [h,Fin.sum_univ_two,h₀,h₁]
  simp only [Finset.prod_singleton,Fintype.card_fin]
  change -((1-u)^2*Real.log (1-u)/(1-u-u) + u^2*Real.log u/(u-(1-u))) = _
  rw [show 1-u-u = 1-2*u by ring,show u-(1-u) = -(1-2*u) by ring,div_neg]
  ring

/-- For 0 < s < 1 the formula may also be written entirely in terms of
the two spectral values and their logarithms. -/
theorem conditional_overlap_log (v w : D → ℂ) (hv : amplitude v v = 1) (hw : amplitude w w = 1)
    (hs : ‖amplitude v w‖ ∈ Ioo 0 1) :
    let s := ‖amplitude v w‖
    let a := (1+s)/2
    let b := (1-s)/2
    conditionalQ (binaryBlocks (1/2) v w) =
      Real.log 2-1/2 + (a^2*Real.log a-b^2*Real.log b)/s := by
  dsimp only
  let s := ‖amplitude v w‖
  have hu : (1-s)/2 ∈ Ioo 0 (1/2:ℝ) := by
    constructor <;> dsimp [s] <;> linarith [hs.1,hs.2]
  rw [(equal_prior_conditional_subentropy v w hv hw).1,binary_curve_log hu,
    show 1-(1-s)/2 = (1+s)/2 by ring,show 1-2*((1-s)/2) = s by ring]
  ring

end Papers.arxiv_2611_30220.BinarySpectra
