/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.QuadraticDiscrimination
public import Papers.arxiv_2611_30220.SharpGuessingEquality

/-! Exact moments of the weighted difference of two pure-state densities
and the quadratic statistic of their binary ensemble. -/
public section
noncomputable section
open Matrix Set
open scoped BigOperators MatrixOrder ComplexOrder
namespace Papers.arxiv_2611_30220.Helstrom
open Quadratic Pinching Measurement Representations
variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The two prior probabilities in a binary ensemble. -/
@[expose] def binaryPrior (p : ℝ) : Fin 2 → ℝ := ![p,1-p]

theorem binary_prior_nonneg {p : ℝ} (hp : p ∈ Icc 0 1) (i : Fin 2) : 0 ≤ binaryPrior p i := by
  fin_cases i <;> simp [binaryPrior,hp.1,sub_nonneg.mpr hp.2]

theorem binary_prior_sum (p : ℝ) : ∑ i, binaryPrior p i = 1 := by
  simp [binaryPrior,Fin.sum_univ_two]

/-- The two pure signal states represented by the unit vectors `v` and `w`. -/
@[expose] def purePair (v w : D → ℂ) : Fin 2 → Matrix D D ℂ := ![projector v, projector w]

/-- The prior-weighted density matrices of a binary pure-state ensemble. -/
@[expose] def binaryBlocks (p : ℝ) (v w : D → ℂ) :=
  signalBlocks (binaryPrior p) (purePair v w)

omit [DecidableEq D] in
theorem purePair_density (v w : D → ℂ) (hv : amplitude v v = 1) (hw : amplitude w w = 1) :
    ∀ i, (purePair v w i).PosSemidef ∧ (purePair v w i).trace = 1 := by
  classical
  intro i
  fin_cases i <;> first | exact projector_density v hv | exact projector_density w hw

omit [DecidableEq D] in
theorem projector_overlap (v w : D → ℂ) :
    (projector v * projector w).trace.re = ‖amplitude v w‖^2 := by
  have hstar : v ⬝ᵥ star w = star (amplitude v w) := by
    simp [amplitude,dotProduct,star_sum,mul_comm]
  change (vecMulVec v (star v) * vecMulVec w (star w)).trace.re = _
  rw [Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_smul,smul_eq_mul,hstar]
  change (amplitude v w * star (amplitude v w)).re = _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

omit [DecidableEq D] in
/-- Weighted projector traces are prior products times squared overlaps. -/
private theorem scaled_overlap (a b : ℝ) (v w : D → ℂ) :
    ((a • projector v)*(b • projector w)).trace.re = a*b*‖amplitude v w‖^2 := by
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul]
  simp only [Complex.smul_re,smul_eq_mul,projector_overlap]
  ring

omit [DecidableEq D] in
theorem binary_pure_statistic (p : ℝ) (v w : D → ℂ) :
    statistic (binaryBlocks p v w) =
      p*(1-p)*‖amplitude v w‖^2 := by
  rw [statistic_eq_unordered]
  simp only [Fin.sum_univ_two,lt_self_iff_false,Fin.zero_lt_one,not_lt_of_ge (Fin.zero_le 1),
    ite_true,ite_false,zero_add,add_zero]
  exact scaled_overlap p (1-p) v w

omit [DecidableEq D] in
theorem difference_second_moment (p : ℝ) (v w : D → ℂ)
    (hv : ∑ i, star (v i) * v i = 1) (hw : ∑ i, star (w i) * w i = 1) :
    let H := binaryBlocks p v w 0 - binaryBlocks p v w 1
    (H*H).trace.re = p^2 + (1-p)^2 - 2*(p*(1-p)*‖amplitude v w‖^2) := by
  let A := p • projector v
  let B := (1-p) • projector w
  change ((A-B)*(A-B)).trace.re = _
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_sub,Matrix.trace_mul_comm B A]
  simp only [Complex.sub_re]
  have hᵥ : amplitude v v = 1 := hv
  have hᵥ' : amplitude w w = 1 := hw
  simp only [A,B,scaled_overlap,hᵥ,hᵥ',norm_one,one_pow,mul_one]
  ring

end Papers.arxiv_2611_30220.Helstrom
