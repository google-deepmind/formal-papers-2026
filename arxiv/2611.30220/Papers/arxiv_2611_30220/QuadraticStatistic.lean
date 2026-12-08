/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.QuadraticGram
public import Mathlib.Analysis.Matrix.Order

/-!
# The purity difference and the ensemble Gram matrix

The statistic in Proposition 24 of arXiv:2611.30220v1, adapted from the author's companion.
The measurement Gram pieces use the square-root construction of the Omega Institute's
Apache-2.0 ClassicalQuantumGram and POVMGram at d3e1e931e66ad4a3f54c95ef96cf723edcd7e792.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Quadratic

open Matrix Set
open scoped BigOperators ComplexOrder

variable {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B]

/-- Half the difference between the purities of the average state and the CQ joint state.
The joint matrix uses the basis ordered by signal coordinate and then classical label. -/
@[expose] def statistic (A : X → Matrix B B ℂ) : ℝ :=
  (((∑ x, A x) * ∑ x, A x).trace.re -
    (blockDiagonal A * blockDiagonal A).trace.re) / 2

/-- Pairwise Hilbert–Schmidt overlap of two prior-weighted signal matrices. -/
@[expose] def overlap (A : X → Matrix B B ℂ) (x z : X) := (A x * A z).trace.re

theorem statistic_eq_overlaps (A : X → Matrix B B ℂ) :
    statistic A = (∑ z ∈ distinctPairs X, overlap A z.1 z.2) / 2 := by
  unfold statistic
  rw [distinct_sum, Matrix.sum_mul, ← Matrix.blockDiagonal_mul, Matrix.trace_blockDiagonal]
  simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, overlap]

/-- With ordered labels the statistic counts each unordered pair once. -/
theorem statistic_eq_unordered {L : Type*} [Fintype L] [LinearOrder L] (A : L → Matrix B B ℂ) :
    statistic A = ∑ x, ∑ z, if x < z then overlap A x z else 0 := by
  rw [statistic_eq_overlaps]
  let f (x z : L) := if x < z then overlap A x z else 0
  have split (x z : L) : (if x ≠ z then overlap A x z else 0) = f x z + f z x := by
    rcases lt_trichotomy x z with h | h | h
    · simp [f, h, h.ne, not_lt_of_ge h.le]
    · simp [f, h]
    · simp [f, h, h.ne', not_lt_of_ge h.le, overlap, Matrix.trace_mul_comm (A x) (A z)]
  simp only [distinctPairs, Finset.sum_filter, Fintype.sum_prod_type, split, Finset.sum_add_distrib]
  change ((∑ x, ∑ z, f x z) + (∑ x, ∑ z, f z x)) / 2 = ∑ x, ∑ z, f x z
  rw [Finset.sum_comm (f := fun x z ↦ f z x)]
  ring

open scoped MatrixOrder

open scoped Classical in
/-- Positive square root of a prior-weighted signal matrix. -/
@[expose] def signalRoot (A : Matrix B B ℂ) : Matrix B B ℂ := CFC.sqrt A

/-- Juxtapose the square roots of the prior-weighted signal operators into a single row. -/
@[expose] def rowRoot (A : X → Matrix B B ℂ) : Matrix B (X × B) ℂ :=
  fun b i ↦ signalRoot (A i.1) b i.2

open scoped Classical in
theorem root_contract (A : Matrix B B ℂ) (hA : A.PosSemidef) :
    signalRoot A * (signalRoot A).conjTranspose = A := by
  unfold signalRoot
  have h : (CFC.sqrt A).conjTranspose = CFC.sqrt A :=
    (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq
  rw [h, CFC.sqrt_mul_sqrt_self _ hA.nonneg]

/-- The off-diagonal blocks of the ensemble Gram matrix give precisely the purity statistic. -/
theorem statistic_eq_gram (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef) :
    statistic A = offSquare ((rowRoot A).conjTranspose * rowRoot A) / 2 := by
  rw [statistic_eq_overlaps]
  congr 1
  apply Finset.sum_congr rfl
  intro xz _
  let U := signalRoot (A xz.1)
  let V := signalRoot (A xz.2)
  let W := U.conjTranspose * V
  have h : (W * W.conjTranspose).trace = (A xz.1 * A xz.2).trace := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [show (U.conjTranspose * V) * (V.conjTranspose * U) =
        (U.conjTranspose * (V * V.conjTranspose)) * U by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm _ U, ← Matrix.mul_assoc, root_contract _ (hA _), root_contract _ (hA _)]
  change (A xz.1 * A xz.2).trace.re = ∑ k : B × B, Complex.normSq (W k.1 k.2)
  rw [← h]
  have hc (v : ℂ) : v * star v = (Complex.normSq v : ℂ) := Complex.mul_conj v
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, hc, Complex.ofReal_re, Fintype.sum_prod_type]

/-- The Gram piece for one effect of a measurement on the ensemble. -/
@[expose] def effectGram (A : X → Matrix B B ℂ) (F : Matrix B B ℂ) :=
  (rowRoot A).conjTranspose * F * rowRoot A

omit [Fintype X] [DecidableEq X] in
theorem labelMass_effectGram (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef)
    (F : Matrix B B ℂ) (x : X) : labelMass (effectGram A F) x = (F * A x).trace.re := by
  let R := signalRoot (A x)
  change (R.conjTranspose * F * R).trace.re = _
  rw [Matrix.trace_mul_cycle, root_contract _ (hA x), Matrix.trace_mul_comm]

end Papers.arxiv_2611_30220.Quadratic
