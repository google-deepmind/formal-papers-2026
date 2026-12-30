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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpinPair

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Block diagonal calculus and the identity action on the qubit
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Fin 4}

theorem op_mul (D H : Op E) (v : E) : (D*H) v = D (H v) := rfl
theorem op_add (D H : Op E) (v : E) : (D+H) v = D v + H v := rfl
theorem op_sub (D H : Op E) (v : E) : (D-H) v = D v - H v := rfl
theorem op_neg (D : Op E) (v : E) : (-D) v = -D v := rfl
theorem op_one (v : E) : (1:Op E) v = v := rfl
theorem op_smul (c : ℂ) (D : Op E) (v : E) : (c • D) v = c • D v := rfl

theorem op_ext {U V : Op (Q E)}
    (hf : ∀ z, (U z).fst = (V z).fst) (hs : ∀ z, (U z).snd = (V z).snd) : U = V :=
  ContinuousLinearMap.ext fun z => Spin.ext (hf z) (hs z)

theorem diag_one : diag (1:Op E) 1 = 1 := op_ext (fun _ => rfl) (fun _ => rfl)

theorem diag_add (U V D H : Op E) :
    diag (U+D) (V+H) = diag U V + diag D H := op_ext (fun _ => rfl) (fun _ => rfl)

theorem diag_smul (U V : Op E) (c : ℂ) :
    diag (c • U) (c • V) = c • diag U V := op_ext (fun _ => rfl) (fun _ => rfl)

theorem diag_mul (U V D H : Op E) :
    diag (U*D) (V*H) = diag U V * diag D H := op_ext (fun _ => rfl) (fun _ => rfl)

/-- `lift` in block diagonal calculus and the identity action on the qubit. -/
def lift : Op E →L[ℂ] Op (Q E) :=
  LinearMap.mkContinuous
    { toFun := fun D => diag D D
      map_add' := fun D H => diag_add D D H H
      map_smul' := fun c D => diag_smul D D c } 1
    (by intro D; rw [one_mul]; exact diag_bound (norm_nonneg _) le_rfl le_rfl)

theorem lift_diag (D : Op E) : lift D = diag D D := rfl

theorem lift_bound (D : Op E) : ‖lift D‖ ≤ ‖D‖ := diag_bound (norm_nonneg D) le_rfl le_rfl

variable [CompleteSpace E]

theorem star_diag (U V : Op E) : star (diag U V) = diag (star U) (star V) := by
  apply ContinuousLinearMap.ext
  intro z
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp only [inner_apply, fst_diag, snd_diag, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem star_lift (U : Op E) : star (lift U) = lift (star U) := star_diag _ _


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
