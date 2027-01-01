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

public import Papers.quantum_learning_and_measurement.LearnBridgeRows
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The Gaussian reference law on rectangular matrices

The columns have independent complex standard normal entries.  We use
the normalized radial density on the entire Euclidean space, so that
the angular and radial parts need never be separated.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

/-- Abbreviation for `EuclideanSpace ℂ (D × Fin l)`. -/
abbrev Grid (D : Type*) (l : ℕ) := EuclideanSpace ℂ (D × Fin l)

variable {D : Type*} [Fintype D] [DecidableEq D] {l t : ℕ}

/-- `rect` is given by `Matrix.of (fun i j => x (i,j))`. -/
def rect (x : Grid D l) : Matrix D (Fin l) ℂ := Matrix.of (fun i j => x (i,j))

/-- `gram` is given by `rect x * (rect x)ᴴ`. -/
def gram (x : Grid D l) : Mat D := rect x * (rect x)ᴴ

/-- `unroll` is given by `WithLp.toLp 2 (fun p => G p.1 p.2)`. -/
def unroll (G : Matrix D (Fin l) ℂ) : Grid D l :=
  WithLp.toLp 2 (fun p => G p.1 p.2)

omit [Fintype D] [DecidableEq D] in
theorem rect_unroll (G : Matrix D (Fin l) ℂ) : rect (unroll G) = G := rfl

omit [Fintype D] [DecidableEq D] in
theorem continuous_rect : Continuous (rect : Grid D l → Matrix D (Fin l) ℂ) :=
  continuous_matrix fun i j => PiLp.continuous_apply 2 _ (i,j)

omit [Fintype D] [DecidableEq D] in
theorem continuous_gram : Continuous (gram : Grid D l → Mat D) :=
  continuous_rect.matrix_mul continuous_rect.matrix_conjTranspose

omit [Fintype D] [DecidableEq D] in
theorem gram_nonneg (x : Grid D l) : 0 ≤ gram x :=
  (posSemidef_self_mul_conjTranspose _).nonneg

omit [DecidableEq D] in
theorem gram_trace (x : Grid D l) : Matrix.trace (gram x) = (‖x‖ : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Matrix.trace, gram, rect, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    of_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow]

theorem norm_le_trace {A : Mat D} (ha : 0 ≤ A) : ‖A‖ ≤ (Matrix.trace A).re := by
  have h := Matrix.nonneg_iff_posSemidef.mp ha
  have ht := (Complex.nonneg_iff.mp h.trace_nonneg).1
  let U : Mat D := h.isHermitian.eigenvectorUnitary
  let v := fun i => (h.isHermitian.eigenvalues i : ℂ)
  have hu : U * star U = 1 := Unitary.coe_mul_star_self _
  have hdiag : diagonal v ≤ algebraMap ℝ (Mat D) (Matrix.trace A).re := by
    rw [Matrix.le_iff, Matrix.algebraMap_eq_diagonal, diagonal_sub]
    refine Matrix.PosSemidef.diagonal fun i => ?_
    change 0 ≤ Complex.ofReal (Matrix.trace A).re - Complex.ofReal (h.isHermitian.eigenvalues i)
    rw [sub_nonneg]
    norm_cast
    rw [h.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    change h.isHermitian.eigenvalues i ≤ ∑ x, h.isHermitian.eigenvalues x
    exact single_le_sum
      (f := h.isHermitian.eigenvalues) (fun i _ => h.eigenvalues_nonneg i) (mem_univ i)
  rw [CStarAlgebra.norm_le_iff_le_algebraMap A ht ha]
  have hs := star_right_conjugate_le_conjugate hdiag U
  rw [← Algebra.commutes (Matrix.trace A).re U, mul_assoc (algebraMap ℝ (Mat D) _), hu,
      mul_one] at hs
  exact (show A = U * diagonal v * star U from h.isHermitian.spectral_theorem).le.trans hs

theorem gram_copies_norm (x : Grid D l) (t : ℕ) :
    ‖copies t (gram x)‖ ≤ (‖x‖ ^ 2) ^ t := by
  apply (norm_le_trace (copies_nonneg t (gram_nonneg x))).trans
  rw [copies_trace, gram_trace, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- `ginibre` is given by `volume.tilted fun x => -‖x‖ ^ 2`. -/
def ginibre (D : Type*) [Fintype D] (l : ℕ) : Measure (Grid D l) :=
  volume.tilted fun x => -‖x‖ ^ 2

omit [DecidableEq D]

theorem radial {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Grid D l => Real.exp (-a * ‖x‖ ^ 2)) volume := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (a : ℂ)) (by simpa using ha) 0 (0 : Grid D l)
  simpa only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.norm_exp, Complex.ofReal_re] using h.norm

theorem radial_unit :
    Integrable (fun x : Grid D l => Real.exp (-‖x‖ ^ 2)) volume := by
  simpa only [neg_one_mul] using radial (D := D) (l := l) (a := 1) zero_lt_one

instance ginibre_probability : IsProbabilityMeasure (ginibre D l) :=
  isProbabilityMeasure_tilted (f := fun x : Grid D l => -‖x‖ ^ 2) radial_unit

theorem ginibre_dominates : (volume : Measure (Grid D l)) ≪ ginibre D l :=
  absolutelyContinuous_tilted (f := fun x : Grid D l => -‖x‖ ^ 2) radial_unit


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
