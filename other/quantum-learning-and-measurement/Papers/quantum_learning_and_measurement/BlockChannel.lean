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

public import Papers.quantum_learning_and_measurement.BlockRealization

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Matrix operations at a feedback node

The delivered channel acts on the entire prefix register P and leaves an
arbitrary reference R untouched. Its Choi matrix is X / card B. The proof
uses the exact partial trace and supplies a Kraus decomposition.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Last

variable {B P R N G : Type*} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype R] [DecidableEq R] [Fintype N] [DecidableEq N] [Fintype G]

/-- `channel` is given by `Matrix.of fun i j => (Fintype.card B : ℂ)⁻¹ * ∑ p, ∑ q, X (i.1, p)
(j.1, q) * ρ (p, i.2) (q, j.2)`. -/
def channel (X : Mat (B × P)) (ρ : Mat (P × R)) : Mat (B × R) :=
  Matrix.of fun i j => (Fintype.card B : ℂ)⁻¹ *
    ∑ p, ∑ q, X (i.1, p) (j.1, q) * ρ (p, i.2) (q, j.2)

omit [Fintype R] [DecidableEq R] [DecidableEq B] in
theorem channel_marginal [Nonempty B] {X : Mat (B × P)} (hx : Device X) (ρ : Mat (P × R))
    (r s : R) : ∑ b, channel X ρ (b, r) (b, s) = ∑ p, ρ (p, r) (p, s) := by
  have htrace (p q : P) :
      (∑ b, X (b, p) (b, q)) = (Fintype.card B : ℂ) * ((1 : Mat P) p q) := by
    change traceOut X p q = _
    rw [hx.2, Matrix.smul_apply, smul_eq_mul]
  simp only [channel, of_apply, ← Finset.mul_sum]
  rw [sum_comm]
  conv_lhs =>
    rhs; arg 2; ext p; rw [sum_comm]
  simp only [← Finset.sum_mul, htrace, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, ← Finset.mul_sum]
  exact inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_pos.ne') _

omit [DecidableEq R] [DecidableEq B] in
theorem channel_tp [Nonempty B] (X : Mat (B × P)) (hx : Device X) (ρ : Mat (P × R)) :
    Matrix.trace (channel X ρ) = Matrix.trace ρ := by
  simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type]
  rw [sum_comm]
  simp_rw [channel_marginal hx]
  rw [sum_comm]

variable (R)

/-- `leg` is given by `Matrix.of (fun b p => Y (b, p) z) ⊗ₖ (1 : Mat R)`. -/
def leg (Y : Mat (B × P)) (z : B × P) : Matrix (B × R) (P × R) ℂ :=
  Matrix.of (fun b p => Y (b, p) z) ⊗ₖ (1 : Mat R)

variable {R}

omit [Fintype B] [DecidableEq B] [DecidableEq P] in
theorem leg_entry (Y : Mat (B × P)) (z : B × P) (ρ : Mat (P × R)) (i j : B × R) :
    (leg R Y z * ρ * (leg R Y z)ᴴ) i j =
      ∑ p, ∑ q, (Y (i.1, p) z * star (Y (j.1, q) z)) * ρ (p, i.2) (q, j.2) := by
  suffices h :
      (∑ q, ∑ p, Y (i.1, p) z * ρ (p, i.2) (q, j.2) * star (Y (j.1, q) z)) =
      ∑ p, ∑ q, (Y (i.1, p) z * star (Y (j.1, q) z)) * ρ (p, i.2) (q, j.2) by
    simpa [leg, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply,
      kroneckerMap_apply, Matrix.one_apply, ite_mul, mul_ite, Finset.sum_mul] using h
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

omit [DecidableEq B] [DecidableEq P] in
theorem channel_kraus (Y : Mat (B × P)) (ρ : Mat (P × R)) :
    channel (Y * Yᴴ) ρ = (Fintype.card B : ℂ)⁻¹ •
      ∑ z, leg R Y z * ρ * (leg R Y z)ᴴ := by
  ext i j
  simp only [channel, of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, leg_entry]
  simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  congr 1
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

omit [DecidableEq B] [DecidableEq P] [DecidableEq R] [Fintype R] in
theorem channel_positive [Finite R] {X : Mat (B × P)} (hx : 0 ≤ X) {ρ : Mat (P × R)} (hr : 0 ≤ ρ) :
    0 ≤ channel X ρ := by
  classical
  let _ := Fintype.ofFinite R
  obtain ⟨Y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  have he : star Y * Y = Yᴴ * (Yᴴ)ᴴ := by rw [star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [he, channel_kraus]
  apply Matrix.PosSemidef.nonneg
  apply Matrix.PosSemidef.smul
  · exact Matrix.posSemidef_sum _ fun _ _ => (Matrix.nonneg_iff_posSemidef.mp hr
      ).mul_mul_conjTranspose_same _
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.nonneg_iff]
    simp [inv_nonneg]

/-- A recorded outcome of a Kraus instrument. -/
def instrument (K : G → Matrix N R ℂ) (ρ : Mat R) : Mat N :=
  ∑ g, K g * ρ * (K g)ᴴ

omit [DecidableEq R] [DecidableEq N] [Fintype N] in
theorem instrument_positive (K : G → Matrix N R ℂ) {ρ : Mat R} (hρ : 0 ≤ ρ) :
    0 ≤ instrument K ρ := by
  apply Matrix.PosSemidef.nonneg
  exact Matrix.posSemidef_sum _ fun _ _ =>
    (Matrix.nonneg_iff_posSemidef.mp hρ).mul_mul_conjTranspose_same _

omit [DecidableEq N] in
theorem instrument_tp {n : ℕ} (K : Fin n → G → Matrix N R ℂ)
    (hk : ∑ b, ∑ g, (K b g)ᴴ * K b g = 1) (ρ : Mat R) :
    ∑ b, Matrix.trace (instrument (K b) ρ) = Matrix.trace ρ := by
  simp only [instrument, trace_sum]
  conv_lhs => arg 2; ext b; arg 2; ext g; rw [trace_mul_cycle]
  simp only [← trace_sum, ← Matrix.sum_mul, hk, Matrix.one_mul]

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
