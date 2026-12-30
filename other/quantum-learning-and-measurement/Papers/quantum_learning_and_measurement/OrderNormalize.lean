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

public import Papers.quantum_learning_and_measurement.OrderLetters

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normalization for three independently assigned phase channels
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


/-- Abbreviation for `Fin 8`. -/
abbrev Ix := Fin 8
/-- `high` is given by `![0,0,0,0,1,1,1,1]`. -/
def high : Ix → Fin 2 := ![0,0,0,0,1,1,1,1]
/-- `mid` is given by `![0,0,1,1,0,0,1,1]`. -/
def mid : Ix → Fin 2 := ![0,0,1,1,0,0,1,1]
/-- `low` is given by `![0,1,0,1,0,1,0,1]`. -/
def low : Ix → Fin 2 := ![0,1,0,1,0,1,0,1]

/-- `ev` is given by `∑ i, ∑ j, F i j * A (code (high i) (high j)) * B (code (mid i) (mid j)) * C
(code (low i) (low j))`. -/
def ev (F : CM) (A B C : Wire) :=
  ∑ i, ∑ j, F i j * A (code (high i) (high j)) *
    B (code (mid i) (mid j)) * C (code (low i) (low j))

/-- `state3` is given by `Matrix.of fun i j => qubit x (high i) (high j) * qubit y (mid i) (mid j)
* qubit z (low i) (low j)`. -/
def state3 (x y z : ℂ) : CM := Matrix.of fun i j =>
  qubit x (high i) (high j) * qubit y (mid i) (mid j) * qubit z (low i) (low j)

theorem ev_trace (F : CM) (x y z : ℂ) :
    ev F (phase x) (phase y) (phase z) = (F * state3 x y z).trace := by
  simp only [ev,state3,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.of_apply,
    on_support, mul_assoc]

/-- `Normal` is given by `∀ x y z : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 → ev F (phase x) (phase y)
(phase z) = 1`. -/
def Normal (F : CM) := ∀ x y z : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 →
  ev F (phase x) (phase y) (phase z) = 1

/-- `leftLin` in normalization for three independently assigned phase channels. -/
def leftLin (F : CM) (B C : Wire) : Wire →ₗ[ℂ] ℂ where
  toFun A := ev F A B C
  map_add' := by
    intro u v
    simp only [ev,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r v
    simp only [ev, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring


/-- `middleLin` in normalization for three independently assigned phase channels. -/
def middleLin (F : CM) (A C : Wire) : Wire →ₗ[ℂ] ℂ where
  toFun B := ev F A B C
  map_add' := by
    intro u v
    simp only [ev,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r v
    simp only [ev, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring


/-- `rightLin` in normalization for three independently assigned phase channels. -/
def rightLin (F : CM) (A B : Wire) : Wire →ₗ[ℂ] ℂ where
  toFun C := ev F A B C
  map_add' := by
    intro u v
    simp only [ev,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r v
    simp only [ev, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem cancel {F : CM} (h : Normal F) (r s t : Fin 3) :
    ev F (pick r) (pick s) (pick t) = offset t * (offset s * (offset r * 1)) := by
  exact coefficient (rightLin F (pick r) (pick s)) (offset s * (offset r * 1))
    (fun z hz => coefficient (middleLin F (pick r) (phase z)) (offset r * 1)
      (fun y hy => coefficient (leftLin F (phase y) (phase z)) 1
        (fun x hx => h x y z hx hy hz) r) s) t

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
