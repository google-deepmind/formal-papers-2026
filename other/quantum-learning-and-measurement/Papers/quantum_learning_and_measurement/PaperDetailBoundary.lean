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

public import Papers.quantum_learning_and_measurement.FisherLaw
public import Papers.quantum_learning_and_measurement.PhaseJoint

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equal priors, a vanishing outcome and the introductory comparison
-/

noncomputable section
namespace QuantumLearning.PaperDetail

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase

/-- `contribution` is given by `if 0 < x^2 then (2*x)^2 / x^2 else 0`. -/
def contribution (x : ℝ) : ℝ := if 0 < x^2 then (2*x)^2 / x^2 else 0

theorem quadratic_example :
    (∀ x : ℝ, HasDerivAt (fun t : ℝ => t^2) (2*x) x) ∧
    contribution 0 = 0 ∧ Tendsto contribution (𝓝[≠] (0:ℝ)) (𝓝 4) := by
  refine ⟨fun x => ?_,by norm_num [contribution],?_⟩
  · have hh := (hasDerivAt_id' x).pow 2
    norm_num at hh
    exact hh
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x ≠ 0 at hx
  simp only [contribution,sq_pos_of_ne_zero hx,ite_true]
  field_simp
  ring

theorem equal_priors {x y : ℝ} :
    max ((x+(1-y))/2) ((y+(1-x))/2) = (1+|x-y|)/2 := by
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (by linarith)]; ring
  rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (by linarith)]; ring

theorem million_example {x y : ℝ} (hx : x = 500006 / 1000000)
    (hy : (x - 1 / 2) / 6 ≤ y - 1 / 2) : 500001/1000000 ≤ y := by linarith

end QuantumLearning.PaperDetail


end

end Papers.quantum_learning_and_measurement
