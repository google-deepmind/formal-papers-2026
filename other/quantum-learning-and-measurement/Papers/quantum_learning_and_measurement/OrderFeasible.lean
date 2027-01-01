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

public import Papers.quantum_learning_and_measurement.OrderUpper

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Each attaining experiment lies in its stated symmetry cone
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


open Metrology

/-- `parSet` is given by `{F | ∃ a b : ℝ, Cube a b 0 ∧ F = shape true a b b 0}`. -/
def parSet : Set CM := {F | ∃ a b : ℝ, Cube a b 0 ∧ F = shape true a b b 0}
/-- `fixSet` is given by `{F | ∃ (a b c : ℝ) (t : ℂ), Slice a b c ‖t‖ ∧ F = shape false a b c t}`.
-/
def fixSet : Set CM := {F | ∃ (a b c : ℝ) (t : ℂ), Slice a b c ‖t‖ ∧ F = shape false a b c t}
/-- `jointSet` is given by `{F | ∃ (a b : ℝ) (t : ℂ), Cube a b ‖t‖ ∧ F = shape true a b b t}`. -/
def jointSet : Set CM := {F | ∃ (a b : ℝ) (t : ℂ), Cube a b ‖t‖ ∧ F = shape true a b b t}

theorem lifted (all : Bool) (a b c t : ℚ) (F : QMatrix)
    (h : ∀ i j : Fin 8, F i j + (0 : ℚ) = qshape all a b c t i j + (0 : ℚ)) :
    toC F = shape all a b c t := by
  rw [← cast_shape]
  have he : F = qshape all a b c t := by
    ext i j
    simpa only [add_zero] using h i j
  rw [he]

theorem parallel_feasible : toC parallelF ∈ parSet := by
  refine ⟨74767/250000,50233/750000, ?_, ?_⟩
  · constructor <;> norm_num [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos]
  · have h := lifted true (74767/250000) (50233/750000) (50233/750000) (0) parallelF
      (by decide +kernel)
    push_cast at *
    exact h

theorem fixed_feasible : toC fixedF ∈ fixSet := by
  refine ⟨18063/50000,913/25000,(1/2-18063/50000-913/25000)/2,(-2911/100000 : ℝ), ?_, ?_⟩
  · constructor <;> norm_num [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos]
  · have h := lifted false (18063/50000) (913/25000) ((1/2-18063/50000-913/25000)/2) (-2911/100000)
      fixedF (by decide +kernel)
    push_cast at *
    exact h

theorem joint_feasible : toC jointF ∈ jointSet := by
  refine ⟨7293/20000,2707/60000,(-20781/1000000 : ℝ), ?_, ?_⟩
  · constructor <;> norm_num [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos]
  · have h := lifted true (7293/20000) (2707/60000) (2707/60000) (-20781/1000000) jointF
      (by decide +kernel)
    push_cast at *
    exact h

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
