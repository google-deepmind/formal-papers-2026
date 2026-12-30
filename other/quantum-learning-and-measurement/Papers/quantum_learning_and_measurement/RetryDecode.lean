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

public import Papers.quantum_learning_and_measurement.RetryWeights

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # A common linear decoder for the two-call outputs

All four columns use the same map. Represent a matrix with constant off-diagonal
entries by its coefficients in the basis consisting of I and the all-ones matrix.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

/-- `J` is given by `Matrix.of fun _ _ => 1`. -/
def J : Table := Matrix.of fun _ _ => 1
/-- `lin` is given by `(p:ℂ) • (1:Table) + (q:ℂ) • J`. -/
def lin (p q : ℝ) : Table := (p:ℂ) • (1:Table) + (q:ℂ) • J

lemma J_star : Jᴴ = J := by ext; simp [J]
lemma J_sq : J * J = (4:ℂ) • J := by
  ext
  simp [J,Matrix.mul_apply,Label]

lemma lin_star (p q : ℝ) : (lin p q)ᴴ = lin p q := by
  simp [lin,conjTranspose_smul,J_star]

lemma lin_entry (p q : ℝ) (i j : Label) :
    lin p q i j = if i=j then ((p+q:ℝ):ℂ) else (q:ℂ) := by
  simp [lin,Matrix.add_apply,Matrix.smul_apply,J,Matrix.one_apply]
  split <;> simp

lemma lin_mul (p q r s : ℝ) :
    lin p q * lin r s = lin (p*r) (p*s+q*r+4*q*s) := by
  simp only [lin,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,J_sq,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul]
  push_cast
  ring

lemma lin_scale (t p q : ℝ) : (t:ℂ) • lin p q = lin (t*p) (t*q) := by
  simp only [lin,smul_add,smul_smul,Complex.ofReal_mul]

lemma lin_one : lin 1 0 = 1 := by simp [lin]

lemma gram_lin (u : ℝ) : gram u = lin (1-u) u := by
  ext i j
  rw [lin_entry,gram,of_apply]
  split <;> simp

/-- `undo` is given by `lin (1/(1-x)) (-x/((1-x)*(1+3*x)))`. -/
def undo : Table := lin (1/(1-x)) (-x/((1-x)*(1+3*x)))
/-- `decode` is given by `undo * postᴴ`. -/
def decode : Matrix Label Port ℂ := undo * postᴴ

lemma undo_gram : undo * gram x = 1 := by
  rw [undo,gram_lin,lin_mul]
  have hx : 0 < 1-x := sub_pos.mpr x_lt_one
  rw [show 1/(1-x)*(1-x) = 1 by field_simp]
  rw [show 1/(1-x)*x + -x/((1-x)*(1+3*x))*(1-x) +
      4*(-x/((1-x)*(1+3*x)))*x = 0 by rw [x_exact]; norm_num, lin_one]

theorem decode_post : decode * post = 1 := by
  rw [decode,Matrix.mul_assoc,gram_post,undo_gram]

/-- `proj` is given by `post * decode`. -/
def proj : Matrix Port Port ℂ := post * decode

theorem proj_star : projᴴ = proj := by
  simp only [proj,decode,conjTranspose_mul,conjTranspose_conjTranspose,undo,lin_star,
    Matrix.mul_assoc]

theorem proj_sq : proj * proj = proj := by
  rw [proj,← Matrix.mul_assoc,Matrix.mul_assoc post decode post,decode_post,Matrix.mul_one]

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
