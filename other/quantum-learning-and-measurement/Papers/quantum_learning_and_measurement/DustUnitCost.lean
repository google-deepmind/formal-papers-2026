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

public import Papers.quantum_learning_and_measurement.DustPolynomial
public import Papers.quantum_learning_and_measurement.DustCubic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Area contribution of one weighted panel
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate


theorem axis_area (n : ℕ) (p a b c : ℤ) :
    (∫ s in (0:ℝ)..1, ((n:ℝ)-s)*(cubic p a b c s)^2) =
      (axisCost n p a b c:ℝ)/840 := by
  unfold axisCost
  rw [← cost_formula]
  unfold cubic
  push_cast
  rfl

theorem weighted_axis (n : ℕ) (p a b c : ℤ) :
    Continuous (fun s => ((n:ℝ)-s)*(cubic p a b c s)^2) := by unfold cubic; fun_prop

theorem panel_cost (n : ℕ) (z : Point) (p : Panel) :
    (∫ s in (0:ℝ)..1, ((n:ℝ)-s)*‖accumulated z p s‖^2) =
      (charge n z p:ℝ)/840 := by
  have he (s : ℝ) : ((n:ℝ)-s)*‖accumulated z p s‖^2 =
      ((n:ℝ)-s)*(cubic z.x p.a.x p.b.x p.c.x s)^2 +
        ((n:ℝ)-s)*(cubic z.y p.a.y p.b.y p.c.y s)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,accumulated]
    simp only [sq,mul_add]
  simp only [he]
  rw [intervalIntegral.integral_add
      ((weighted_axis _ _ _ _ _).intervalIntegrable _ _)
      ((weighted_axis _ _ _ _ _).intervalIntegrable _ _),axis_area,axis_area,charge]
  push_cast
  ring

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
