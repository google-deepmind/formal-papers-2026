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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseLabel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Orthogonal population sectors with an arbitrary ancilla
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Pure
variable {R : Type} [Fintype R] (x : Q × R → ℂ)


/-- `vector` is given by `if a.1 = i then x a else 0`. -/
def vector (i : Q) (a : Q × R) : ℂ := if a.1 = i then x a else 0

/-- `block` is given by `vecMulVec (vector x i) (star (vector x j))`. -/
def block (i j : Q) := vecMulVec (vector x i) (star (vector x j))

/-- `population` is given by `(star (vector x i) ⬝ᵥ vector x i).re`. -/
def population (i : Q) := (star (vector x i) ⬝ᵥ vector x i).re

theorem nonnegative (i : Q) : 0 ≤ population x i :=
  (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (vector x i))).1

theorem population_eq (i : Q) :
    star (vector x i) ⬝ᵥ vector x i = (population x i : ℂ) := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (vector x i))).2.symm

theorem populations :
    (vecMulVec x (star x)).trace.re = population x 0 + population x 1 := by
  rw [trace_vecMulVec,dotProduct_comm,population,population,← Complex.add_re]
  apply congrArg Complex.re
  rw [dotProduct,dotProduct,dotProduct,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨i,r⟩ _ => ?_
  fin_cases i <;> simp [vector]

theorem orthogonal {i j : Q} (h : i ≠ j) :
    star (vector x i) ⬝ᵥ vector x j = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : a.1 = i
  · simp [vector,ha,h]
  · simp [vector,ha]

theorem block_mul (i j k l : Q) :
    block x i j * block x k l =
      if j=k then (population x j : ℂ) • block x i l else 0 := by
  rw [block,block,vecMulVec_mul_vecMulVec,vecMulVec_smul]
  split
  · rename_i h
    subst k
    rw [population_eq,block]
  · rename_i h
    rw [orthogonal x h,zero_smul]

theorem block_trace (i : Q) : (block x i i).trace = (population x i : ℂ) := by
  rw [block,trace_vecMulVec,dotProduct_comm,population_eq]

omit [Fintype R] in
theorem block_star (i j : Q) : (block x i j)ᴴ = block x j i := by
  rw [block,block,conjTranspose_vecMulVec,star_star]

omit [Fintype R] in
theorem nominal_blocks (v : ℝ) :
    Block.Last.channel (channel v) (vecMulVec x (star x)) =
      block x 0 0 + block x 1 1 + (v:ℂ) • (block x 0 1 + block x 1 0) := by
  ext ⟨i,r⟩ ⟨j,s⟩ : 1
  rw [channel,action]
  fin_cases i <;> fin_cases j <;>
    simp [correlation,block,vector,vecMulVec]

omit [Fintype R] in
theorem derivative_blocks (v : ℝ) :
    Block.Last.channel (phaseDerivative v) (vecMulVec x (star x)) =
      (Complex.I*v) • (block x 1 0 - block x 0 1) := by
  ext ⟨i,r⟩ ⟨j,s⟩ : 1
  rw [phaseDerivative,action]
  fin_cases i <;> fin_cases j <;>
    simp [direction,block,vector,vecMulVec]

end Pure
end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
