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

public import Papers.quantum_learning_and_measurement.OrderAchieved
public import Papers.quantum_learning_and_measurement.OrderSupport

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform bounds separated strictly from all three printed endpoints
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


open Metrology
variable {a b c : ℝ} {t : ℂ} {Ω : Type} [Fintype Ω] {H : Ω → CM}

/-- `parallelU` is given by `2113402999/1000000000`. -/
def parallelU : ℚ := 2113402999/1000000000
/-- `fixedU` is given by `2177868999/1000000000`. -/
def fixedU : ℚ := 2177868999/1000000000
/-- `jointU` is given by `2187461999/1000000000`. -/
def jointU : ℚ := 2187461999/1000000000

theorem parallel_upper (hH : ∀ i, (H i).PosSemidef)
    (q : Cube a b 0) (he : ∑ i, H i = shape true a b b 0) :
    oneFisher H phaseState phaseDerivative ≤ (parallelU : ℝ) := by
  apply (upper_design parallel_verified H hH).trans
  rw [he]
  apply check_parallel q
  decide +kernel

theorem fixed_upper (hH : ∀ i, (H i).PosSemidef)
    (q : Slice a b c ‖t‖) (he : ∑ i, H i = shape false a b c t) :
    oneFisher H phaseState phaseDerivative ≤ (fixedU : ℝ) := by
  apply (upper_design fixed_verified H hH).trans
  rw [he]
  apply check_fixed q _ _ (16184/100000) (159408/100000)
  decide +kernel

theorem joint_upper (hH : ∀ i, (H i).PosSemidef)
    (q : Cube a b ‖t‖) (he : ∑ i, H i = shape true a b b t) :
    oneFisher H phaseState phaseDerivative ≤ (jointU : ℝ) := by
  apply (upper_design joint_verified H hH).trans
  rw [he]
  apply check_joint q _ _ (|gain true jointG|/6)
    (average jointG - tr8 ends jointG + 2*(|gain true jointG|/6))
  decide +kernel

theorem strict_upper :
    (parallelU : ℝ) < 2113403/1000000 ∧ (fixedU : ℝ) < 2177869/1000000 ∧
    (jointU : ℝ) < 2187462/1000000 := by
  norm_num [parallelU, fixedU, jointU]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
