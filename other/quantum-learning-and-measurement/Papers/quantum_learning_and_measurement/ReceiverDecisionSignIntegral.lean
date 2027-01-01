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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSignEven

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The accumulated cost of the even response
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*}

/-- `densityBound` is given by `P.rate x y t * (2*Real.sin (a+expense P t x y))`. -/
def densityBound (P : Segment E H) (x y : E) (a t : ℝ) :=
  P.rate x y t * (2*Real.sin (a+expense P t x y))

theorem density_continuous (P : Segment E H) (x y : E) (a : ℝ) :
    Continuous (densityBound P x y a) := by
  have he : Continuous (fun t => expense P t x y) :=
    continuous_iff_continuousAt.mpr (fun t => (expense_deriv P x y t).continuousAt)
  exact (P.smooth x y).mul (continuous_const.mul (Real.continuous_sin.comp (continuous_const.add
      he)))

theorem density_value (P : Segment E H) (x y : E) (a : ℝ) :
    (∫ t in (0:ℝ)..P.time, densityBound P x y a t) =
      2*(Real.cos a - Real.cos (a + cost P x y)) := by
  let F := fun t => (-2:ℝ)*Real.cos (a+expense P t x y)
  have h (t : ℝ) : HasDerivAt F (densityBound P x y a t) t := by
    have hd := (((expense_deriv P x y t).const_add a).cos).const_mul (-2)
    convert hd using 1
    unfold densityBound
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((density_continuous P x y a).intervalIntegrable _ _)]
  simp only [F,expense,cost,intervalIntegral.integral_same,add_zero]
  ring

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
