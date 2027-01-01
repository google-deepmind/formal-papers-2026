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

public import Papers.quantum_learning_and_measurement.RetryInstrument

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Born probabilities on each clean input -/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

open scoped Kronecker

/-- Each column is the result of a call to the device that produced that column.
The same instruction, apply the gate on the first qutrit, is used for all labels. -/
def call (A : Bundle) : Bundle := Matrix.of fun i g =>
  ((gate g ⊗ₖ (1 : Matrix D D ℂ)) * A) i g

lemma call_entry (A : Bundle) (i j : D) (g : Label) :
    call A (i,j) g = (gate g * block A g) i j := by
  simp [call,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,block]

lemma call_retained : call retained = frame := by
  ext ⟨i,j⟩ g
  rw [call_entry,third_call]
  rfl

lemma call_amp (p : ℝ) (A : Bundle) : call (amp p A) = amp p (call A) := by
  ext i g
  simp only [call,amp,of_apply,Matrix.mul_smul,Matrix.smul_apply]

theorem retry_output (k : ℝ) : call (again k * post) = amp (rate k) frame := by
  rw [on_again,call_amp,call_retained]

/-- Complete the frame readout on the orthogonal space as well. -/
lemma readout_complete : frameᴴᴴ * frameᴴ + complementᴴ * complement = 1 := by
  have h : (frame*frameᴴ)*(frame*frameᴴ) = frame*frameᴴ := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc frame frameᴴ frame,orthogonal,Matrix.mul_one]
  rw [complement,conjTranspose_sub,conjTranspose_one,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_one,h,sub_self,sub_zero,add_sub_cancel]

theorem retry_readout (k : ℝ) : frameᴴ * call (again k * post) =
    amp (rate k) (1:Table) ∧ complement * call (again k * post) = 0 := by
  rw [retry_output,amp,amp,Matrix.mul_smul,Matrix.mul_smul,orthogonal,complement,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,orthogonal,Matrix.mul_one,
    sub_self,smul_zero]
  exact ⟨rfl,rfl⟩

lemma amp_sq {m n : Type} {p : ℝ} (hp : 0 ≤ p) (A : Matrix m n ℂ) (i : m) (j : n) :
    Complex.normSq (amp p A i j) = p * Complex.normSq (A i j) := by
  rw [amp,Matrix.smul_apply,smul_eq_mul,Complex.normSq_mul,Complex.normSq_ofReal,
    ← sq,Real.sq_sqrt hp]

theorem first_law {k : ℝ} (hk : w k < x) (i g : Label) :
    Complex.normSq ((guess k * post) i g) =
      if i = g then (1-rate k)*k^2/denom k else (1-rate k)/denom k := by
  rw [on_guess,amp_sq (sub_nonneg.mpr (rate_unit hk).2.le),answer,
    amp_sq (div_nonneg (by norm_num) (denom_pos k).le),lin_entry]
  split <;> rw [Complex.normSq_ofReal] <;> ring

theorem third_law {k : ℝ} (hk : w k < x) (i g : Label) :
    Complex.normSq ((frameᴴ * call (again k * post)) i g) =
      if i = g then rate k else 0 := by
  rw [(retry_readout k).1,amp_sq (rate_unit hk).1.le,Matrix.one_apply]
  split <;> simp

/-- Joint probability of a retry and the correct answer. -/
theorem retry_prob {k : ℝ} (hk : w k < x) (g : Label) :
    ∑ i, Complex.normSq ((frameᴴ * call (again k * post)) i g) = rate k := by
  simp [third_law hk]

/-- `miss` is given by `∑ i : Label, if i=g then 0 else Complex.normSq ((guess k * post) i g) +
Complex.normSq ((frameᴴ * call (again k * post)) i g)`. -/
def miss (k : ℝ) (g : Label) : ℝ :=
  ∑ i : Label, if i=g then 0 else
    Complex.normSq ((guess k * post) i g) +
    Complex.normSq ((frameᴴ * call (again k * post)) i g)

theorem error_prob {k : ℝ} (hk : w k < x) (g : Label) : miss k g = cleanError k := by
  have h : ∀ i : Label, (if i=g then 0 else
      Complex.normSq ((guess k * post) i g) +
      Complex.normSq ((frameᴴ * call (again k * post)) i g)) =
      (1-rate k)/denom k - (if i=g then (1-rate k)/denom k else 0) := by
    intro i
    rw [first_law hk,third_law hk]
    split <;> simp
  unfold miss
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  simp [Label,cleanError]
  ring

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
