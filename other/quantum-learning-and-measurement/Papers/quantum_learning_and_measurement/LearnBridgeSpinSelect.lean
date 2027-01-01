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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpinPrefix

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Deferred computational and Y-basis readout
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

/-- `select` is given by `if isY then halfRoot • (first + (if positive then -Complex.I else
Complex.I) • second) else if positive then first else second`. -/
def select (isY positive : Bool) : Q E →L[ℂ] E :=
  if isY then halfRoot • (first + (if positive then -Complex.I else Complex.I) • second)
    else if positive then first else second

theorem select_outcome (isY positive : Bool) (v : Q E) :
    select isY positive v = outcome isY positive v := by
  cases isY <;> cases positive <;> rfl

theorem select_norm (isY : Bool) (v : Q E) :
    ‖select isY true v‖^2 + ‖select isY false v‖^2 = ‖v‖^2 := by
  cases isY
  · exact (WithLp.prod_norm_sq_eq_of_L2 v).symm
  exact y_normalized v

theorem select_lift (isY positive : Bool) (D : Op E) (v : Q E) :
    select isY positive (lift D v) = D (select isY positive v) := by
  cases isY <;> cases positive <;>
    simp [select_outcome,outcome,y,lift_diag,fst_diag,snd_diag]

theorem select_place (isY positive : Bool) (v : Q E) (h : H) :
    send (select isY positive) (place h v) = atom (outcome isY positive v) h := by
  rw [place_apply,map_add,send_atom,send_atom,select_outcome,select_outcome]
  cases isY <;> cases positive
  · simp [outcome, (prepZ_apply h).2, zero_atom, lower_snd]
  · simp [outcome, (prepZ_apply h).1, zero_atom, lower_fst]
  · simp [outcome, y, (prepZ_apply h).1, (prepZ_apply h).2, lower_fst, lower_snd,
      atom_smul, smul_atom, add_atom, smul_add]
  · simp only [outcome, ↓reduceIte, y, (prepZ_apply h).1, (prepZ_apply h).2, smul_zero,
      add_zero, atom_smul, lower_fst, lower_snd, neg_smul, zero_add, smul_neg, smul_add,
      add_atom, smul_atom, add_right_inj]
    rw [← neg_one_smul ℂ (halfRoot • Complex.I • h),
      ← neg_one_smul ℂ (halfRoot • Complex.I • v.snd)]
    simp only [atom_smul, smul_atom]

theorem select_action (isY positive : Bool) (D : Op E) (A : Op H) (u : Joint E (Q H)) :
    send (select isY positive) (action D (lift A) u) =
      action D A (send (select isY positive) u) := by
  have he : (send (select isY positive)).comp (action D (lift A)) =
      (action D A).comp (send (select isY positive)) := by
    apply Joint.ext
    intro v h
    simp only [ContinuousLinearMap.comp_apply,action_atom,send_atom,select_lift]
  exact DFunLike.congr_fun he u


end Register
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
