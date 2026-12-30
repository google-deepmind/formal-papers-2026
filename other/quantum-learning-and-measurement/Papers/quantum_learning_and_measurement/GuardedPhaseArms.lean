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

public import Papers.quantum_learning_and_measurement.GuardedPhaseQubit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two physical tester arms and the relative rotation

The preparation amplitudes a and e obey a² + e² = 1/2 in scaled
Choi coordinates. Interchanging them swaps the populations. A rotation
on the equal input-output subspace is extended by the identity on its
orthogonal complement, so the second arm uses a fixed unitary.
-/

open Matrix Phase QuantumLearning.CombFactor
open Phase.Metrology (join_gram)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.GuardedPhase

/-- `inputAmp` is given by `diagonal ![(a : ℂ),(e : ℂ)]`. -/
def inputAmp (a e : ℝ) : Mat Q := diagonal ![(a : ℂ),(e : ℂ)]

/-- `rotate` is given by `!![c,s;-s,c]`. -/
def rotate (c s : ℝ) : Mat Q := !![c,s;-s,c]

/-- `extend` is given by `embed K + (1-embed 1)`. -/
def extend (K : Mat Q) := embed K + (1-embed 1)

/-- `arms` is given by `(carry Q (inputAmp a e))ᴴ * (extend (rotate c s) * carry Q (inputAmp e
a))`. -/
def arms (a e c s : ℝ) : Mat Wire :=
  (carry Q (inputAmp a e))ᴴ * (extend (rotate c s) * carry Q (inputAmp e a))

variable {a e c s : ℝ}

theorem embed_trace (A : Mat Q) : (embed A).trace = A.trace := by
  simp [trace,embed,Fintype.sum_prod_type]

theorem embed_carry (A : Mat Q) (f : Q → ℂ) :
    embed A * carry Q (diagonal f) = embed (A * diagonal f) := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  by_cases h : i = j <;> by_cases h' : k = l <;>
    simp [embed,carry,Matrix.mul_apply,Fintype.sum_prod_type,h,h',Matrix.one_apply,
      diagonal_apply,eq_comm]

theorem input_adj (a e : ℝ) : (inputAmp a e)ᴴ = inputAmp a e := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [inputAmp]

theorem input_test (h : a ^ 2 + e ^ 2 = 1 / 2) :
    tester channelSpace ((carry Q (inputAmp a e))ᴴ * carry Q (inputAmp a e)) := by
  refine ⟨posSemidef_conjTranspose_mul_self _,fun X hx => ?_⟩
  have hd : traceOut (X-1) = 0 := hx.2
  rw [foldSub,sub_eq_zero,traceOut_one] at hd
  rw [carry_adjoint,input_adj,carry_mul,trace_mul_comm,trace_carry_mul,hd,Matrix.mul_smul,
    Matrix.mul_one,trace_smul]
  apply Complex.ext <;>
    simp [Q,trace,inputAmp,Fin.sum_univ_two]
  nlinarith only [h]

theorem rotate_unitary (h : c ^ 2 + s ^ 2 = 1) : (rotate c s)ᴴ * rotate c s = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.mul_apply,rotate,Fin.sum_univ_two] <;> nlinarith only [h]

theorem extend_unitary {K : Mat Q} (h : Kᴴ * K = 1) : (extend K)ᴴ * extend K = 1 := by
  simp [extend,embed_adj,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,embed_mul,h]

theorem arms_cross (h : a ^ 2 + e ^ 2 = 1 / 2) (hu : c ^ 2 + s ^ 2 = 1) :
    cross channelSpace (arms a e c s) := by
  let A := carry Q (inputAmp a e)
  let B := extend (rotate c s) * carry Q (inputAmp e a)
  refine ⟨Aᴴ*A,Bᴴ*B,input_test h,?_,join_gram A B⟩
  unfold B
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (extend (rotate c s))ᴴ,
    extend_unitary (rotate_unitary hu),Matrix.one_mul]
  exact input_test (by rw [add_comm,h])

theorem embed_extend (A K : Mat Q) : embed A * extend K = embed (A*K) := by
  rw [extend,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,embed_mul,embed_mul,
    Matrix.mul_one,sub_self,add_zero]

theorem arms_trace (A : Mat Q) (a e c s : ℝ) :
    (scaled A * arms a e c s).trace =
      2 * (A * inputAmp a e * rotate c s * inputAmp e a).trace := by
  rw [scaled,arms,carry_adjoint,input_adj,Matrix.smul_mul,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,inputAmp,inputAmp,embed_carry,embed_extend,embed_carry,trace_smul,
    embed_trace,Complex.real_smul]
  norm_num

theorem nominal_trace (v a e c s : ℝ) :
    (channel v * arms a e c s).trace =
      ((4*a*e*c + 2*v*s*(a^2-e^2) : ℝ) : ℂ) := by
  rw [channel,arms_trace]
  simp only [trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_two]
  simp [inputAmp,rotate,correlation]
  ring

theorem derivative_trace (v a e c s : ℝ) :
    (phaseDerivative v * arms a e c s).trace =
      Complex.I * ((2*v*s*(a^2+e^2) : ℝ) : ℂ) := by
  rw [phaseDerivative,arms_trace]
  simp only [trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_two]
  simp [inputAmp,rotate,direction]
  ring

/-- `retained` is given by `(√(1+noise v*b^2))⁻¹`. -/
def retained (v b : ℝ) := (√(1+noise v*b^2))⁻¹

variable {v b : ℝ}

theorem retained_identity (hv : Valid v) (b : ℝ) :
    (1 + noise v * b^2) * retained v b ^ 2 = 1 := by
  have hp : 0 < 1+noise v*b^2 := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (noise_pos hv).le (sq_nonneg _))
  rw [retained,inv_pow,Real.sq_sqrt hp.le,mul_inv_cancel₀ hp.ne']

theorem rotation_identity (hv : Valid v) (ha : a ^ 2 = (1 + b) / 4) (he : e ^ 2 = (1 - b) / 4) :
    (4*a*e*retained v b)^2 + (b*retained v b/v)^2 = 1 := by
  have hv0 := hv.1
  rw [← retained_identity hv b, mul_pow, mul_pow, mul_pow,ha,he,div_pow,mul_pow,noise]
  field_simp
  ring

/-- A feasible block at any prescribed strength, including zero and
one. The formulas divide only by quantities that stay positive. -/
theorem phase_block (hv : Valid v) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∃ Z, cross channelSpace Z ∧ (channel v * Z).trace = (retained v b : ℂ) ∧
      (phaseDerivative v * Z).trace = Complex.I * (b : ℂ) * (retained v b : ℂ) := by
  let a := √((1+b)/4)
  let e := √((1-b)/4)
  have ha : a^2 = (1+b)/4 := Real.sq_sqrt (by linarith only [hb.1])
  have he : e^2 = (1-b)/4 := Real.sq_sqrt (by linarith only [hb.2])
  have hsum : a^2+e^2 = 1/2 := by linarith only [ha,he]
  have hdiff : a^2-e^2 = b/2 := by linarith only [ha,he]
  let c := 4*a*e*retained v b
  let s := b*retained v b/v
  have hs : v*s = b*retained v b := mul_div_cancel₀ _ hv.1.ne'
  have hc : 4*a*e*c = (1-b^2)*retained v b := by
    unfold c
    rw [← mul_assoc,← sq,mul_pow,mul_pow,ha,he]
    ring
  refine ⟨arms a e c s,arms_cross hsum (rotation_identity hv ha he),?_,?_⟩
  · rw [nominal_trace,hc,hdiff,mul_assoc 2 v s,hs]
    congr 1
    ring
  · rw [derivative_trace,hsum,mul_assoc 2 v s,hs]
    push_cast
    ring

end QuantumLearning.GuardedPhase

end

end Papers.quantum_learning_and_measurement
