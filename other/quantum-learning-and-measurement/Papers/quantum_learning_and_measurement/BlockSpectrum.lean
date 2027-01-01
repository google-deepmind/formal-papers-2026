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

public import Papers.quantum_learning_and_measurement.BlockState

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Scores and a spectral cutoff

A complex linear functional on all matrix units determines the Hermitian score
matrix. Its trace norm is controlled by testing the sign of that matrix. This
module records the columns and spectral projections actually used in the proof.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

variable {d D I A : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [CStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]

variable [Fintype I] (m : Model D d) (w : Wires I D A) (ψ : State A)

/-- Common-parameter insertion summed over specimen labels. -/
def moment : Mat d →ₗ[ℂ] ℂ where
  toFun B := ψ.val (∑ i, w.put i (m.tangent B))
  map_add' B C := by simp only [map_add, Finset.sum_add_distrib]
  map_smul' c B := by simp only [map_smul, ← Finset.smul_sum, RingHom.id_apply]

theorem moment_apply (B : Mat d) :
    moment m w ψ B = ψ.val (∑ i, w.put i (m.tangent B)) := rfl

/-- `score` is given by `Matrix.of fun a b => moment m w ψ (e b a)`. -/
def score : Mat d := Matrix.of fun a b => moment m w ψ (e b a)

theorem score_hermitian : (score m w ψ).IsHermitian := by
  ext a b
  simp only [score, conjTranspose_apply, of_apply, moment_apply, ← map_star, star_sum,
    m.star_tangent, star_e]

theorem expand_units (B : Mat d) : B = ∑ a, ∑ b, B a b • e a b := by
  simpa only [e, smul_single, smul_eq_mul, mul_one] using matrix_eq_sum_single B

/-- The score identity for every complex direction, hence also for Hermitian ones. -/
theorem score_pairing (B : Mat d) :
    Matrix.trace (B * score m w ψ) = moment m w ψ B := by
  rw [expand_units B]
  simp only [Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul, e, trace_single_mul,
    score, of_apply, map_sum, map_smul, smul_eq_mul, one_mul]

theorem norm_moment {B : Mat d} (hB : ‖B‖ ≤ 1) :
    ‖moment m w ψ B‖ ≤ 2 * (Fintype.card I : ℝ) := by
  apply (ψ.contractive _).trans
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : I, (2 : ℝ) := by
      apply sum_le_sum
      intro i _
      apply (NonUnitalStarAlgHom.norm_apply_le _ _).trans
      exact (m.norm_tangent B).trans (by linarith)
    _ = 2 * (Fintype.card I : ℝ) := by simp [mul_comm]

/-- Fields of `Resolution` for scores and a spectral cutoff: `U`, `ev`, `left`, `right`, `eig`. -/
structure Resolution (Y : Mat d) where
  /-- `Resolution.U` has type `Mat d`. -/
  U : Mat d
  /-- `Resolution.ev` has type `d → ℝ`. -/
  ev : d → ℝ
  /-- `Resolution.left` has type `star U * U = 1`. -/
  left : star U * U = 1
  /-- `Resolution.right` has type `U * star U = 1`. -/
  right : U * star U = 1
  /-- `Resolution.eig` has type `Y * U = U * diagonal (fun a => (ev a : ℂ))`. -/
  eig : Y * U = U * diagonal (fun a => (ev a : ℂ))

namespace Resolution

/-- `ofHermitian` in scores and a spectral cutoff. -/
def ofHermitian {Y : Mat d} (h : Y.IsHermitian) : Resolution Y where
  U := h.eigenvectorUnitary
  ev := h.eigenvalues
  left := Unitary.coe_star_mul_self _
  right := Unitary.coe_mul_star_self _
  eig := by
    conv_lhs => lhs; rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [mul_assoc, Unitary.coe_star_mul_self, mul_one]
    rfl

variable {Y : Mat d} (s : Resolution Y)

/-- `rotate` is given by `s.U * diagonal f * star s.U`. -/
def rotate (f : d → ℂ) : Mat d := s.U * diagonal f * star s.U

theorem rotate_mul (f g : d → ℂ) :
    s.rotate f * s.rotate g = s.rotate (fun a => f a * g a) := by
  unfold rotate
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ (star s.U) s.U, s.left,
    mul_one, mul_assoc s.U, diagonal_mul_diagonal]

theorem rotate_star (f : d → ℂ) (h : ∀ a, star (f a) = f a) :
    star (s.rotate f) = s.rotate f := by
  have hd : star (diagonal f) = diagonal f := by
    rw [star_eq_conjTranspose, diagonal_conjTranspose, show star f = f from funext h]
  simp only [rotate, star_mul, star_star, hd, mul_assoc]

theorem rotate_trace (f : d → ℂ) :
    Matrix.trace (s.rotate f * Y) = ∑ a, (s.ev a : ℂ) * f a := by
  rw [trace_mul_comm, rotate, ← mul_assoc, ← mul_assoc, s.eig, mul_assoc s.U,
    trace_mul_cycle, s.left, one_mul, diagonal_mul_diagonal, trace_diagonal]

theorem square_trace :
    (Matrix.trace (Y * Y)).re = ∑ a, s.ev a ^ 2 := by
  have h : s.rotate (fun a => (s.ev a : ℂ)) = Y := by
    rw [rotate, ← s.eig, mul_assoc, s.right, mul_one]
  have t := s.rotate_trace fun a => (s.ev a : ℂ)
  rw [h] at t
  simp only [t, Complex.re_sum, Complex.re_ofReal_mul, Complex.ofReal_re, sq]

/-- `cut` is given by `s.rotate fun a => if a ∈ u then 1 else 0`. -/
def cut (u : Finset d) : Mat d := s.rotate fun a => if a ∈ u then 1 else 0

theorem cut_projection (u : Finset d) : IsStarProjection (s.cut u) := by
  constructor
  · unfold IsIdempotentElem cut
    rw [rotate_mul]
    congr 1
    ext a
    by_cases h : a ∈ u <;> simp [h]
  · exact s.rotate_star _ fun a => by by_cases h : a ∈ u <;> simp [h]

theorem cut_sum (u : Finset d) :
    s.cut u = ∑ a ∈ u, s.U * e a a * star s.U := by
  rw [← Finset.sum_mul, ← Finset.mul_sum, cut, rotate]
  suffices diagonal (fun a => if a ∈ u then (1 : ℂ) else 0) = ∑ a ∈ u, e a a by rw [this]
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.sum_apply, e, single_apply]
  · simp only [diagonal_apply, h, ↓reduceIte, Matrix.sum_apply, e, single_apply]
    symm
    apply sum_eq_zero
    intro a _
    split
    · grind
    · rfl

/-- `signs` is given by `if 0 ≤ s.ev a then 1 else -1`. -/
def signs (a : d) : ℂ := if 0 ≤ s.ev a then 1 else -1

theorem norm_sign : ‖s.rotate s.signs‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), sq, ← CStarRing.norm_star_mul_self,
    s.rotate_star s.signs (by intro a; unfold signs; split <;> simp), s.rotate_mul]
  have hf : (fun a => s.signs a * s.signs a) = (fun _ => 1) := by
    funext a
    unfold signs
    split <;> simp
  rw [hf, rotate, diagonal_one, mul_one, s.right]
  exact (IsStarProjection.one _).norm_le

theorem sign_trace : (Matrix.trace (s.rotate s.signs * Y)).re = ∑ a, |s.ev a| := by
  rw [rotate_trace, Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : 0 ≤ s.ev a
  · simp [signs, h, abs_of_nonneg h]
  · simp [signs, h, abs_of_neg (lt_of_not_ge h)]

theorem column_norm (a : d) : ∑ b, ‖s.U b a‖ ^ 2 = 1 := by
  have h := congrArg (fun M : Mat d => M a a) s.left
  apply Complex.ofReal_injective
  simpa only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Complex.star_def,
    Complex.conj_mul', Matrix.one_apply_eq, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_one] using h

end Resolution

variable {m w ψ} (s : Resolution (score m w ψ))

theorem score_mass :
    ∑ a, |s.ev a| ≤ 2 * (Fintype.card I : ℝ) := by
  rw [← s.sign_trace, score_pairing]
  exact (Complex.re_le_norm _).trans (norm_moment m w ψ s.norm_sign)

theorem score_column (a : d) :
    s.ev a ^ 2 = ∑ b, ‖moment m w ψ (s.U * e a b)‖ ^ 2 := by
  have h (b : d) : moment m w ψ (s.U * e a b) = s.U b a * s.ev a := by
    rw [← score_pairing, trace_mul_comm, ← mul_assoc, s.eig, trace_mul_comm, e,
      trace_single_mul, one_smul, Matrix.mul_diagonal]
  simp only [h, norm_mul, mul_pow, ← Finset.sum_mul, s.column_norm,
    one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
