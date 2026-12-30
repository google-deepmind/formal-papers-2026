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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkCubic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Distinct spin statistics on the one-cell averages of indistinguishable baths
-/

open Finset Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Control.Counterexample

open Spin Mesh Probe
variable {T t : ℝ} {q p n : ℕ}

/-- `steps` is given by `box T (id : Cells n n)`. -/
def steps (T : ℝ) (n : ℕ) := box T (id : Cells n n)

theorem steps_ordered (hT : 0 < T) (n : ℕ) : steps T n ⊆ simplex T n := by
  intro x hx
  refine ⟨?_,fun i j hij => cells_ordered hT hij (mem_box.mp hx i) (mem_box.mp hx j)⟩
  intro i _
  exact Set.Ico_subset_Icc_self (cell_subset hT _ (mem_box.mp hx i))

theorem third_gap (hT : 0 < T) :
    0 < gap T (single hT true) (single hT false) (letter 1) (letter 2) := by
  let A := steps T 1 ×ˢ steps T 2
  have hs : A ⊆ simplex T 1 ×ˢ simplex T 2 :=
    Set.prod_mono (steps_ordered hT _) (steps_ordered hT _)
  have hm : MeasurableSet A := (box_measurable _ _).prod (box_measurable _ _)
  have hp : 0 < volume.real A := by
    change 0 < ((volume.prod volume) (steps T 1 ×ˢ steps T 2)).toReal
    rw [Measure.prod_prod,ENNReal.toReal_mul]
    refine mul_pos ?_ ?_ <;>
      rw [steps,← Measure.real,box_real hT (by decide)] <;>
      exact pow_pos (step_pos hT (by decide)) _
  let f (b : Bool) := (single hT b).moment (letter 1) (letter 2)
  have hi (b) : IntegrableOn (f b) (simplex T 1 ×ˢ simplex T 2) :=
    Weight.moment_integrable zero_lt_one _ _ _ _
  have h₀ : 0 < ∫ _x in A, ‖(1/8:ℂ)‖ := by
    rw [setIntegral_const,smul_eq_mul]
    exact mul_pos hp (norm_pos_iff.mpr (by norm_num))
  have he : Set.EqOn (fun x => ‖(1/8:ℂ)‖) (fun x => ‖f true x - f false x‖) A := by
    intro x hx
    exact congrArg norm (third hT x ⟨box_subset hT _ hx.1,box_subset hT _ hx.2⟩).symm
  rw [setIntegral_congr_fun hm he] at h₀
  exact h₀.trans_le (setIntegral_mono_set ((hi true).sub (hi false)).norm
    (Eventually.of_forall fun x => norm_nonneg _) (Eventually.of_forall fun _ hx => hs hx))

theorem spin_separates (hT : 0 < T) :
    0 < oneBit T (single hT true) (single hT false) := by
  refine (oneBit_nonneg _ _ _).lt_of_ne fun h => (third_gap hT).ne' ?_
  exact finite_moment_zero zero_lt_one hT h.symm _ _

/-- `system` in distinct spin statistics on the one-cell averages of indistinguishable baths. -/
def system (T : ℝ) (flag : Bool) : Device 1 := {E := Space, bath := model T flag}

theorem changes_distance (hT : 0 < T) {D : Device.{0} 1 → Device.{0} 1 → ℝ}
    (h : Operational T D) :
    D (system T true) (system T false) = 0 ∧
    0 < D ((system T true).averaged hT 1) ((system T false).averaged hT 1) :=
  by
    constructor
    · refine (h.zero (U := system T true) (V := system T false) zero_lt_one hT).mpr ?_
      exact same_spin hT
    refine lt_of_lt_of_le ?_ (h.lower ((system T true).averaged hT 1)
      ((system T false).averaged hT 1))
    exact spin_separates hT


end QuantumLearning.Control.Counterexample
end

end Papers.quantum_learning_and_measurement
