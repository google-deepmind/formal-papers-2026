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

public import Papers.quantum_learning_and_measurement.LearnBridgeCascade

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Scalar response and the leading operator product
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x : ℝ} {m n k : ℕ}

/-- `evalState` is given by `(expect e).comp (ContinuousLinearMap.apply ℂ (Op E) (1 : Op E))`. -/
def evalState (e : E) : Action E →L[ℂ] ℂ :=
  (expect e).comp (ContinuousLinearMap.apply ℂ (Op E) (1 : Op E))

omit [CompleteSpace E] in
theorem evalState_apply (e : E) (L : Action E) : evalState e L = expect e (L 1) := rfl

omit [CompleteSpace E] in
theorem evalState_bound {e : E} (he : ‖e‖ = 1) (L : Action E) :
    ‖evalState e L‖ ≤ ‖L‖ := by
  rw [evalState_apply, expect_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [he, one_mul]
  refine ((L 1).le_opNorm e).trans ?_
  rw [he, mul_one]
  exact (L.le_opNorm (1 : Op E)).trans
    (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)

/-- `coeff` is given by `evalState e (cascade ps j)`. -/
def coeff (ps : List (Pulse E R)) (e : E) (j : ℕ) := evalState e (cascade ps j)

theorem coeff_controlled (ps : List (Pulse E R)) {e : E} (he : ‖e‖ = 1) :
    Controlled (coeff ps e) ((R+R)*ps.length) :=
  (cascade_controlled ps).linear (evalState_bound he)

theorem coeff_lead (ps : List (Pulse E R)) (e : E) :
    coeff ps e ps.length = expect e (lead ps) := by
  rw [coeff, evalState_apply, cascade_lead]

theorem coeff_next (ps : List (Pulse E R)) (e : E) : coeff ps e (ps.length + 1) = 0 := by
  rw [coeff, cascade_next]
  exact (evalState e).map_zero

theorem coeff_tsum (ps : List (Pulse E R)) (e : E) (hx : |x| ≤ 1) :
    (∑' j, coeff ps e j * (x : ℂ)^j) = expect e (value (cascade ps) x 1) := by
  rw [← evalState_apply, ← value_linear (cascade_controlled ps) (evalState e) hx]
  refine tsum_congr fun j => ?_
  rw [smul_eq_mul, mul_comm]
  rfl


end QuantumLearning.Control.Probe
end

end Papers.quantum_learning_and_measurement
