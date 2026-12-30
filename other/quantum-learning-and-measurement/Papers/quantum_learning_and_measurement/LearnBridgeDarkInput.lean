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

public import Papers.quantum_learning_and_measurement.LearnBridgeFeedbackCalibration

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A qubit with an unreachable early projection
-/

open Finset Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Control.Counterexample

open Spin Mesh Probe
variable {T t : ℝ} {q p n : ℕ}

/-- Abbreviation for `Q ℂ`. -/
abbrev Space := Q ℂ

/-- `initial` is given by `prepZ 1`. -/
def initial : Space := prepZ 1

theorem initial_norm : ‖initial‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [initial,WithLp.prod_norm_sq_eq_of_L2,(prepZ_apply _).1,(prepZ_apply _).2]
  simp

/-- `early` is given by `if flag then diag 0 1 else 0`. -/
def early (flag : Bool) : Op Space := if flag then diag 0 1 else 0

/-- `pulse` is given by `if j = 0 then (Set.Iio (T/2)).piecewise (fun _ => early flag) (fun _ =>
X) else fun _ => 0`. -/
def pulse (T : ℝ) (flag : Bool) (j : Fin 3) : ℝ → Op Space :=
  if j = 0 then (Set.Iio (T/2)).piecewise (fun _ => early flag) (fun _ => X)
  else fun _ => 0

/-- `model` in A qubit with an unreachable early projection. -/
def model (T : ℝ) (flag : Bool) : Bath Space 1 where
  e := initial
  unit := initial_norm
  field := pulse T flag
  hermitian j t u v := by
    by_cases h : j = 0
    · simp only [pulse,h,ite_true,Set.piecewise]
      split
      · cases flag <;> simp [early,fst_diag,snd_diag]
      simp [fst_X,snd_X,add_comm]
    simp [pulse,h]
  bochner j := by
    rw [pulse]
    split
    · exact StronglyMeasurable.piecewise measurableSet_Iio stronglyMeasurable_const
        stronglyMeasurable_const
    exact stronglyMeasurable_const
  bound j t := by
    by_cases h : j = 0
    · simp only [pulse,h,ite_true,Set.piecewise]
      split
      · cases flag
        · simp [early]
        exact diag_bound zero_le_one (by simp) ContinuousLinearMap.norm_id_le
      exact norm_pauli 0
    simp [pulse,h]

theorem early_dark (flag : Bool) (ht : t < T / 2) (j : Fin 3) :
    (model T flag).field j t initial = 0 := by
  apply Spin.ext <;> cases flag <;> by_cases h : j = 0 <;>
    simp [model,pulse,h,Set.piecewise,ht,early,initial,fst_diag,snd_diag,(prepZ_apply _).2]

theorem late_same (ht : T / 2 ≤ t) (j : Fin 3) :
    (model T true).field j t = (model T false).field j t := by
  by_cases h : j = 0 <;> simp [model,pulse,h,Set.piecewise,not_lt.mpr ht]


end QuantumLearning.Control.Counterexample
end

end Papers.quantum_learning_and_measurement
