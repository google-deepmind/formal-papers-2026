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

public import Papers.quantum_learning_and_measurement.StopBridgeOrdering
public import Papers.quantum_learning_and_measurement.StopBridgeSurvive

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}


variable {a : Counter p} {k j l : ℕ} {ks : List ℕ}
namespace Four

theorem sqrt_below {x a : ℝ} (hx : 0 ≤ x) (ha : x < a ^ 2) (hb : 0 ≤ a) :
    Real.sqrt x < a := by
  exact (sq_lt_sq₀ (Real.sqrt_nonneg _) hb).mp ((Real.sq_sqrt hx).trans_lt ha)

theorem sqrt_above {x a : ℝ} (ha : a ^ 2 < x) (hb : 0 ≤ a) :
    a < Real.sqrt x := by
  exact (sq_lt_sq₀ hb (Real.sqrt_nonneg _)).mp
    (ha.trans_eq (Real.sq_sqrt ((sq_nonneg _).trans ha.le)).symm)

theorem round_forward :
    1.4135 < multiplier 4 [1,2] ∧ multiplier 4 [1,2] < 1.4145 := by
  have hl : 1.732 < Real.sqrt 3 := sqrt_above (by norm_num) (by norm_num)
  have hu : Real.sqrt 3 < 1.733 := sqrt_below (by norm_num) (by norm_num) (by norm_num)
  norm_num [multiplier,forward]
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith only [hl,hu]

theorem round_backward :
    1.4365 < multiplier 4 [2,1] ∧ multiplier 4 [2,1] < 1.4375 := by
  have hl : 1.4142 < Real.sqrt 2 := sqrt_above (by norm_num) (by norm_num)
  have hu : Real.sqrt 2 < 1.4143 := sqrt_below (by norm_num) (by norm_num) (by norm_num)
  have hv : 3.695 < Real.sqrt (8+4*Real.sqrt 2) :=
    sqrt_above (by linarith only [hl]) (by norm_num)
  have hw : Real.sqrt (8+4*Real.sqrt 2) < 3.696 :=
    sqrt_below (by positivity) (by linarith only [hu]) (by norm_num)
  norm_num [multiplier,backward]
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith only [hl,hu,hv,hw]

theorem different : multiplier 4 [1,2] < multiplier 4 [2,1] :=
  round_forward.2.trans ((by norm_num : (1.4145:ℝ) < 1.4365).trans round_backward.1)

end Four
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
