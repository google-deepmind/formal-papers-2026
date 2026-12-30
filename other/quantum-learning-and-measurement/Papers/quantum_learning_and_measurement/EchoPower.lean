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

public import Papers.quantum_learning_and_measurement.UnitaryPureGate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite chords for the powered unitary

The estimate follows from two telescoping identities for the actual
gate, valid at arbitrary distances and without any commutativity
between the nominal and the alternative unitaries.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n : Type} [Fintype n] [DecidableEq n] {m : ℕ} {U V : Mat n}

lemma echo_op_unitary (hu : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  by_cases h : Nonempty n
  · have hs : ‖U‖ * ‖U‖ = 1 := by
      rw [← CStarRing.norm_star_mul_self, star_eq_conjTranspose, hu, norm_one]
    nlinarith
  · have : IsEmpty n := not_nonempty_iff.mp h
    have hz : U = 0 := by ext i; exact isEmptyElim i
    simp [hz]

lemma echo_op_step (hu : Uᴴ * U = 1) (V : Mat n) : ‖(V - U) * Uᴴ‖ ≤ ‖V - U‖ := by
  calc
    _ ≤ ‖V - U‖ * ‖Uᴴ‖ := norm_mul_le _ _
    _ ≤ ‖V - U‖ := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_of_le_one_right (norm_nonneg _) (echo_op_unitary hu)

lemma echo_power_step (hm : 0 < m) (hu : Uᴴ * U = 1) (V : Mat n) :
    pureGate (m + 1) U V - U =
      (V - U) * Uᴴ * pureGate m U V + (pureGate m U V - U) := by
  rw [pureGate_succ hm, Matrix.sub_mul, mul_eq_one_comm.mp hu, Matrix.sub_mul,
    Matrix.one_mul]
  abel

theorem echo_power_distance (hm : 0 < m) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ‖pureGate m U V - U‖ ≤ (m : ℝ) * ‖V - U‖ := by
  induction m, hm using Nat.le_induction with
  | base => simp [pureGate_one]
  | succ m hm ih =>
    rw [echo_power_step hm hu, Nat.cast_add, Nat.cast_one]
    have hs := norm_mul_le_of_le (echo_op_step hu V)
      (echo_op_unitary (pureGate_unitary (m := m) hu hv))
    exact (norm_add_le_of_le hs ih).trans_eq (by ring)

lemma echo_power_step₂ (hm : 0 < m) (hu : Uᴴ * U = 1) (V : Mat n) :
    pureGate (m + 1) U V - U - (m + 1) • (V - U) =
      (V - U) * Uᴴ * (pureGate m U V - U) + (pureGate m U V - U - m • (V - U)) := by
  rw [echo_power_step hm hu, succ_nsmul, Matrix.mul_sub, Matrix.mul_assoc (V - U) Uᴴ U,
    hu, Matrix.mul_one]
  abel

theorem echo_power_chord (hm : 0 < m) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ‖pureGate m U V - U - m • (V - U)‖ ≤
      (m : ℝ) * ((m : ℝ) - 1) / 2 * ‖V - U‖ ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => simp [pureGate_one]
  | succ m hm ih =>
    rw [echo_power_step₂ hm hu, Nat.cast_add, Nat.cast_one]
    have hs := norm_mul_le_of_le (echo_op_step hu V) (echo_power_distance hm hu hv)
    exact (norm_add_le_of_le hs ih).trans_eq (by ring)


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
