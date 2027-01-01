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

public import Papers.quantum_learning_and_measurement.CertFiniteLifetime

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single retained qubit suffices under ordinary one-sided confidence
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open Integrated.Cuts
open UnitaryMemory
open Real
open QuantumLearning.CombFactor (Ket)
variable {D : Type} [Fintype D] [DecidableEq D] {ε η S : ℝ} {k n L t : ℕ}
variable {C : Mat (D × D)}

theorem qubit_scale {d : ℝ} (hd : 0 < d) (he : 0 < ε) :
    Resources.cost d (d/ε) ε = d/ε := by
  rw [Resources.cost,Resources.linear,Resources.quadratic,max_eq_left]
  apply div_le_div_of_nonneg_left hd.le he
  field_simp
  linarith only [he]

theorem one_qubit (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    ∃ n : ℕ, 0 < n ∧
       n ≤ 1752195 * (dim D / ε * log (1/η)) ∧
       Achieved D n (1+⌈dim D / ε⌉₊) 1 (dim D / ε) ε η := by
  let : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have hp := dim_pos (n := D)
  have hl : (0:ℕ) < 1+⌈dim D / ε⌉₊ := by omega
  have hi := lifetime_upper (k := 1) hd he he' (div_nonneg hp.le he.le)
    (by rw [Nat.cast_one,mul_one,Nat.add_sub_cancel_left]; exact Nat.le_ceil _ :
      dim D / ε ≤ ((1+⌈dim D / ε⌉₊-1:ℕ):ℝ) * ((1:ℕ):ℝ))
    hl (by omega) hη hη'
  rwa [qubit_scale hp he] at hi

theorem state_upper (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1 / 2) (hl : 0 < L) :
    ∃ n : ℕ, 0 < n ∧
       n ≤ 1752195 * (dim D / ε^2 * log (1/η)) ∧ Achieved D n L 0 0 ε η := by
  let : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have hi := lifetime_upper hd he he' le_rfl
    (by simp : (0:ℝ) ≤ ((L-1:ℕ):ℝ) * (0:ℕ)) hl (Nat.zero_le _) hη hη'
  simpa only [Resources.cost,Resources.linear,Resources.quadratic,zero_div,
    add_zero,mul_one,max_eq_right (div_le_div_of_nonneg_left (dim_pos (n:=D)).le
      (sq_pos_of_pos he) (by nlinarith : ε^2 ≤ ε))] using hi

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
