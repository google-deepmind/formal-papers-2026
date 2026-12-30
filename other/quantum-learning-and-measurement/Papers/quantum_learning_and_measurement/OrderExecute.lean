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

public import Papers.quantum_learning_and_measurement.OrderPairState

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The routed matrix is the output of the actual two-stage channel
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {k n : Type} [Fintype n]
theorem sandwich_sum (B : Matrix k n ℂ) (G : Mat n) (i j : k) :
    (B*G*Bᴴ) i j = ∑ a, ∑ b, B i a * G a b * conj (B j b) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Finset.sum_mul]
  rw [Finset.sum_comm]

/-- `actLast` is given by `Matrix.of fun i j => X i j * qubit z i.1 j.1`. -/
def actLast (z : ℂ) (X : Mat Lab) : Mat Lab :=
  Matrix.of fun i j => X i j * qubit z i.1 j.1

theorem two_stage (U : Matrix Lab PairIx ℂ) (x y z : ℂ) :
    routed (splitRows U) * state3 x y z * (routed (splitRows U))ᴴ =
    actLast z (U * pairState x y * Uᴴ) := by
  ext i j
  obtain ⟨i,p⟩ := i
  obtain ⟨j,q⟩ := j
  rw [actLast,Matrix.of_apply,sandwich_sum,sandwich_sum, double_sum]
  simp only [routed,splitRows,Matrix.of_apply,(unpack _ _).1,(unpack _ _).2,pair_entry,
    ite_mul,zero_mul,apply_ite (⇑(starRingEnd ℂ)),map_zero,mul_ite,mul_zero,Finset.sum_ite_irrel,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const_zero,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem last_execute (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ) (x y z : ℂ) :
    lastRows v U * state3 x y z * (lastRows v U)ᴴ =
    actLast z (U * (diagonal v * pairState x y * (diagonal v)ᴴ) * Uᴴ) := by
  rw [lastRows,two_stage,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
