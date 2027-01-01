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

public import Papers.quantum_learning_and_measurement.RetryDecode

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # The two possible useful outputs form one quantum instrument

The third Kraus operator makes the map valid even on inputs outside the
four-dimensional signal space. That branch never occurs for the promised pure
states. The two useful outputs have different dimensions.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

/-- `amp` is given by `(Real.sqrt p : ℂ) • A`. -/
def amp {m n : Type} (p : ℝ) (A : Matrix m n ℂ) : Matrix m n ℂ :=
  (Real.sqrt p : ℂ) • A

lemma amp_mul {m n l : Type} [Fintype n] (p : ℝ)
    (A : Matrix m n ℂ) (B : Matrix n l ℂ) : amp p A * B = amp p (A * B) := by
  rw [amp,amp,Matrix.smul_mul]

lemma amp_gram {m n : Type} [Fintype m] {p : ℝ} (hp : 0 ≤ p)
    (A : Matrix m n ℂ) : (amp p A)ᴴ * amp p A = (p:ℂ) • (Aᴴ * A) := by
  rw [amp,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.star_def,
    Complex.conj_ofReal,← Complex.ofReal_mul,← sq,Real.sq_sqrt hp]

/-- `answer` is given by `amp (1/denom k) (lin (k-1) 1)`. -/
def answer (k : ℝ) : Table := amp (1/denom k) (lin (k-1) 1)

lemma answer_gram (k : ℝ) : (answer k)ᴴ * answer k = gram (w k) := by
  rw [answer,amp_gram (by exact div_nonneg (by norm_num) (denom_pos k).le),
    lin_star,lin_mul,lin_scale,gram_lin]
  have hd := denom_pos k
  congr 1
  · unfold w
    field_simp
    unfold denom
    ring
  · unfold w
    ring

lemma split_gram {k : ℝ} (hk : w k < x) :
    (amp (1-rate k) (answer k))ᴴ * amp (1-rate k) (answer k) +
    (amp (rate k) retained)ᴴ * amp (rate k) retained = postᴴ * post := by
  obtain ⟨lo,hi⟩ := rate_unit hk
  rw [amp_gram (sub_nonneg.mpr hi.le),amp_gram lo.le,answer_gram,gram_retained,gram_post]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,gram,of_apply]
  split
  · push_cast
    ring
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_add,rate_split hk]

/-- `guess` is given by `amp (1-rate k) (answer k) * decode`. -/
def guess (k : ℝ) : Matrix Label Port ℂ := amp (1-rate k) (answer k) * decode
/-- `again` is given by `amp (rate k) retained * decode`. -/
def again (k : ℝ) : Matrix Port Port ℂ := amp (rate k) retained * decode
/-- `rest` is given by `1 - proj`. -/
def rest : Matrix Port Port ℂ := 1 - proj

theorem on_guess (k : ℝ) : guess k * post = amp (1-rate k) (answer k) := by
  rw [guess,Matrix.mul_assoc,decode_post,Matrix.mul_one]

theorem on_again (k : ℝ) : again k * post = amp (rate k) retained := by
  rw [again,Matrix.mul_assoc,decode_post,Matrix.mul_one]

theorem on_rest : rest * post = 0 := by
  rw [rest,proj,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,decode_post,Matrix.mul_one,sub_self]

lemma rest_sq : restᴴ * rest = 1 - proj := by
  rw [rest,conjTranspose_sub,conjTranspose_one,proj_star,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,proj_sq,sub_self,sub_zero]

lemma compress {m : Type} [Fintype m] (A : Matrix m Label ℂ) :
    (A * decode)ᴴ * (A * decode) = decodeᴴ * (Aᴴ * A) * decode := by
  simp only [conjTranspose_mul,Matrix.mul_assoc]

/-- The instrument is normalized for every two-qutrit input. -/
theorem complete {k : ℝ} (hk : w k < x) :
    (guess k)ᴴ * guess k + (again k)ᴴ * again k + restᴴ * rest = 1 := by
  rw [guess,again,compress,compress,← Matrix.add_mul,← Matrix.mul_add,
      split_gram hk,← compress,← proj,proj_star,proj_sq,rest_sq,add_sub_cancel]

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
