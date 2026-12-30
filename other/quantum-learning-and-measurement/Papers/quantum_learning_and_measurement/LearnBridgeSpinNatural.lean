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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpinRegister

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Compatibility of a local operation with the joint-state embedding
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
namespace Spin
open Probe Volterra Joint

variable {l b r t : ℝ} {j : Fin 3} {g : Choice}

open Setting
namespace Register

variable {A C : Op (Q E)} {B D : Op (Q H)}

theorem send_mul (B D : Op H) :
    send (E := E) (B*D) = send B * send D := by
  apply Joint.ext
  intro v h
  rw [send_atom,op_mul,op_mul,send_atom,send_atom]

/-- `Matches` is given by `∀ h : H, ∀ v : Q E, send B (place h v) = place h (A v)`. -/
def Matches (A : Op (Q E)) (B : Op (Q H)) :=
  ∀ h : H, ∀ v : Q E, send B (place h v) = place h (A v)

theorem Matches.id : Matches (1:Op (Q E)) (1:Op (Q H)) := by
  intro h v
  rw [op_one,place_apply,map_add,send_atom,send_atom,op_one,op_one]

theorem Matches.mul (ha : Matches A B) (hc : Matches C D) : Matches (A*C) (B*D) := by
  intro h v
  rw [send_mul,op_mul,hc,ha,op_mul]

theorem Matches.add (ha : Matches A B) (hc : Matches C D) : Matches (A+C) (B+D) := by
  intro h v
  have he : send (E := E) (B+D) = send B + send D := by
    apply Joint.ext
    intro w u
    rw [op_add,send_atom,send_atom,send_atom,op_add,atom_add]
  rw [he,op_add,ha,hc,op_add,map_add]

theorem Matches.smul (ha : Matches A B) (c : ℂ) : Matches (c • A) (c • B) := by
  intro h v
  have he : send (E := E) (c • B) = c • send B := by
    apply Joint.ext
    intro w u
    rw [op_smul,send_atom,send_atom,op_smul,atom_smul]
  rw [he,op_smul,ha,op_smul,map_smul]

theorem matches_X : Matches (X : Op (Q E)) (X : Op (Q H)) := by
  intro h v
  have hu : X (prepZ h) = lower h := Spin.ext rfl rfl
  have hl : X (lower h) = prepZ h := Spin.ext rfl rfl
  rw [place_apply,map_add,send_atom,send_atom,hu,hl,place_apply,fst_X,snd_X,add_comm]

theorem matches_Y : Matches (Y : Op (Q E)) (Y : Op (Q H)) := by
  intro h v
  have hu : Y (prepZ h) = Complex.I • lower h := by
    apply Spin.ext
    · change (-Complex.I) • (0:H) = Complex.I • (0:H)
      simp
    rfl
  have hl : Y (lower h) = (-Complex.I) • prepZ h := by
    apply Spin.ext
    · rfl
    change Complex.I • (0:H) = (-Complex.I) • (0:H)
    simp
  rw [place_apply,map_add,send_atom,send_atom,hu,hl,place_apply,fst_Y,snd_Y,
    atom_smul,atom_smul,smul_atom,smul_atom,add_comm]

theorem matches_Z : Matches (Z : Op (Q E)) (Z : Op (Q H)) := by
  intro h v
  have hu : Z (prepZ h) = prepZ h := by
    apply Spin.ext
    · rfl
    exact neg_zero
  have hl : Z (lower h) = -lower h := by
    apply Spin.ext
    · exact neg_zero.symm
    rfl
  rw [place_apply,map_add,send_atom,send_atom,hu,hl,place_apply,fst_Z,snd_Z,
    ← neg_one_smul ℂ (lower h),← neg_one_smul ℂ v.snd,atom_smul,smul_atom]

theorem matches_pauli (k : Fin 3) :
    Matches (pauli k : Op (Q E)) (pauli k : Op (Q H)) := by
  fin_cases k
  · exact matches_X
  · exact matches_Y
  exact matches_Z


end Register
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
