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

public import Papers.quantum_learning_and_measurement.PhaseMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Hilbert–Schmidt geometry of output-input Choi vectors

We use the unnormalized vectorization throughout. Multiplying the
normalized Choi identities by the input dimension gives this convention.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.EchoMemory

variable {a b : Type}

/-- A column in output-input order. -/
def ket (P : Matrix b a ℂ) : Matrix (b × a) Unit ℂ := of fun z _ => P z.1 z.2

/-- `outer` is given by `ket P * (ket Q)ᴴ`. -/
def outer (P Q : Matrix b a ℂ) : Mat (b × a) := ket P * (ket Q)ᴴ

/-- `response` is given by `outer Q P + outer P Q`. -/
def response (P Q : Matrix b a ℂ) : Mat (b × a) := outer Q P + outer P Q

lemma outer_apply (P Q : Matrix b a ℂ) (x y : b × a) :
    outer P Q x y = P x.1 x.2 * conj (Q y.1 y.2) := by
  simp [outer,ket,Matrix.mul_apply]

variable [Fintype a] [Fintype b]

/-- `hs` is given by `(Pᴴ * Q).trace`. -/
def hs (P Q : Matrix b a ℂ) : ℂ := (Pᴴ * Q).trace

/-- `probe` is given by `((ket P)ᴴ * T * ket Q) () ()`. -/
def probe (P Q : Matrix b a ℂ) (T : Mat (b × a)) : ℂ :=
  ((ket P)ᴴ * T * ket Q) () ()

lemma hs_vec (P Q : Matrix b a ℂ) :
    ((ket P)ᴴ * ket Q) () () = hs P Q := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,ket,of_apply,
    hs,trace,diag_apply]
  exact Finset.sum_comm

lemma probe_outer (P Q X Y : Matrix b a ℂ) :
    probe P Q (outer X Y) = hs P X * hs Y Q := by
  rw [probe,outer,← Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_apply]
  rw [Fintype.sum_unique]
  exact congrArg₂ (· * ·) (hs_vec P X) (hs_vec Y Q)

lemma probe_add (P Q : Matrix b a ℂ) (X Y : Mat (b × a)) :
    probe P Q (X+Y) = probe P Q X + probe P Q Y := by
  rw [probe,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply]
  rfl

lemma probe_smul (P Q : Matrix b a ℂ) (c : ℂ) (X : Mat (b × a)) :
    probe P Q (c • X) = c * probe P Q X := by
  rw [probe,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
  rfl

variable {ω : Type} [Fintype ω]

lemma probe_sum (P Q : Matrix b a ℂ) (T : ω → Mat (b × a)) :
    probe P Q (∑ h, T h) = ∑ h, probe P Q (T h) := by
  rw [probe,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply]
  rfl

lemma hs_conj (P Q : Matrix b a ℂ) : conj (hs P Q) = hs Q P := by
  rw [hs,hs,← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]

lemma hs_smul_left (c : ℂ) (P Q : Matrix b a ℂ) : hs (c • P) Q = conj c * hs P Q := by
  rw [hs,hs,conjTranspose_smul,Matrix.smul_mul,trace_smul,Complex.star_def,smul_eq_mul]

lemma hs_smul_right (c : ℂ) (P Q : Matrix b a ℂ) : hs P (c • Q) = c * hs P Q := by
  rw [hs,hs,Matrix.mul_smul,trace_smul,smul_eq_mul]

lemma hs_sub (P Q : Matrix b a ℂ) :
    hs (P-Q) (P-Q) = hs P P - hs P Q - (hs Q P - hs Q Q) := by
  simp only [hs,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub]
  ring

lemma hs_nonneg (P : Matrix b a ℂ) : 0 ≤ hs P P :=
  (posSemidef_conjTranspose_mul_self P).trace_nonneg

lemma hs_zero {P : Matrix b a ℂ} (h : hs P P = 0) : P = 0 :=
  Matrix.conjTranspose_mul_self_eq_zero.mp
    ((posSemidef_conjTranspose_mul_self P).trace_eq_zero_iff.mp h)

lemma hs_sum_square (P : ω → Matrix b a ℂ) :
    (∑ h, hs (P h) (P h)) = (∑ h, (P h)ᴴ * P h).trace :=
  (trace_sum _ _).symm

/-- Equality of the two total energies and their mixed pairing forces
pointwise equality, even on zero-weight paths. -/
theorem rigidity {P Q : ω → Matrix b a ℂ}
    (he : ∑ h, hs (P h) (P h) = ∑ h, hs (Q h) (Q h))
    (hm : ∑ h, hs (Q h) (P h) = ∑ h, hs (Q h) (Q h)) :
    ∀ h, P h = Q h := by
  have hm' : ∑ h, hs (P h) (Q h) = ∑ h, hs (Q h) (Q h) := by
    simpa only [map_sum,hs_conj] using congrArg (starRingEnd ℂ) hm
  have hz : ∑ h, hs (P h-Q h) (P h-Q h) = 0 := by
    simp only [hs_sub,Finset.sum_sub_distrib,he,hm,hm',sub_self]
  intro h
  exact sub_eq_zero.mp (hs_zero ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => hs_nonneg _)).mp hz h (Finset.mem_univ h)))


end Phase.EchoMemory
end

end Papers.quantum_learning_and_measurement
