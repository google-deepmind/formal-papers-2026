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

public import Papers.quantum_learning_and_measurement.LearnBridgePlanChoices

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Embedding the active spin while the remaining register is idle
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

/-- `lower` is given by `Spin.join 0 1`. -/
def lower : E →L[ℂ] Q E := Spin.join 0 1

theorem lower_fst (v : E) : (lower v).fst = 0 := rfl
theorem lower_snd (v : E) : (lower v).snd = v := rfl

theorem decompose (w : Q E) : prepZ w.fst + lower w.snd = w := by
  apply Spin.ext
  · change w.fst + 0 = w.fst
    exact add_zero _
  change 0 + w.snd = w.snd
  exact zero_add _

/-- `place` in embedding the active spin while the remaining register is idle. -/
def place (h : H) : Q E →L[ℂ] Joint E (Q H) :=
  (Joint.pair (E := E) (prepZ h)).comp first + (Joint.pair (E := E) (lower h)).comp second

theorem place_apply (h : H) (w : Q E) :
    place h w = atom w.fst (prepZ h) + atom w.snd (lower h) := rfl

theorem atom_zero (h : H) : atom (0:E) h = 0 := map_zero (Joint.pair (E := E) h)

theorem zero_atom (v : E) : atom v (0:H) = 0 := by
  simp [atom]

theorem prepare_unit (isY : Bool) (v : E) : ‖prepare isY v‖ = ‖v‖ := by
  have he : ‖halfRoot‖^2 = (2:ℝ)⁻¹ := by
    rw [sq, ← norm_mul, halfRoot_sq, norm_inv, Complex.norm_ofNat]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  cases isY
  · change ‖v‖^2 + ‖(0:E)‖^2 = ‖v‖^2
    simp
  change ‖halfRoot • v‖^2 + ‖halfRoot • v‖^2 = ‖v‖^2
  rw [norm_smul, mul_pow, he]
  ring

theorem place_prepare (h : H) (isY : Bool) (v : E) :
    place h (prepare isY v) = atom v (prepare isY h) := by
  rw [place_apply]
  cases isY
  · rw [prepare,prepare,ite_eq_right (by decide),ite_eq_right (by decide),(prepZ_apply v).1,
      (prepZ_apply v).2,atom_zero,add_zero]
  rw [prepare,prepare,ite_eq_left rfl,ite_eq_left rfl,(prepX_apply v).1,(prepX_apply v).2,
    smul_atom,smul_atom,← atom_smul,← atom_smul,← atom_add]
  exact congrArg (atom v) (by
    rw [← map_smul,← map_smul]
    exact (decompose (prepX h)))

theorem action_place (D : Op E) (B : Op (Q H)) (h : H) (v : Q E) :
    action D B (place h v) = send B (place h (lift D v)) := by
  simp only [place_apply,map_add,action_atom,send_atom,lift_diag,fst_diag,snd_diag]


end Register
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
