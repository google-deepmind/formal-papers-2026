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

public import Papers.quantum_learning_and_measurement.LearnBridgeOutcomes

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Completeness and Born weights for the recorded pulse
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x : ℝ} {m n k : ℕ}
variable {u v : ℕ → Op E} {D D' : Op E}

/-- `IsometrySeries` is given by `∀ x : ℝ, |x| ≤ 1 → ContinuousLinearMap.adjoint (value u x) *
value u x = 1`. -/
def IsometrySeries (u : ℕ → Op E) :=
  ∀ x : ℝ, |x| ≤ 1 → ContinuousLinearMap.adjoint (value u x) * value u x = 1

theorem result_total (hu : IsometrySeries u) (hx : |x| ≤ 1) :
    ∑ o : Out, effect (result u x o) 1 = (4:ℂ) • (1 : Op E) := by
  have hp : effect (value u x) 1 = 1 := by rw [effect, mul_one, hu x hx]
  have hm : effect (value u (-x)) 1 = 1 := by
    rw [effect, mul_one, hu (-x) (by rwa [abs_neg])]
  simp [Fintype.sum_prod_type, Fintype.sum_option, result, branch, y_total, hp, hm]
  module

/-- `expect` is given by `(innerSL ℂ e).comp (ContinuousLinearMap.apply ℂ E e)`. -/
def expect (e : E) : Op E →L[ℂ] ℂ := (innerSL ℂ e).comp (ContinuousLinearMap.apply ℂ E e)

omit [CompleteSpace E] in
theorem expect_apply (e : E) (D : Op E) : expect e D = inner ℂ e (D e) := rfl

omit [CompleteSpace E] in
theorem expect_one (e : E) : expect e 1 = (↑(‖e‖^2) : ℂ) := by
  change inner ℂ e e = _
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

theorem expect_effect (K X : Op E) (v : E) :
    expect v (effect K X) = expect (K v) X := by
  change inner ℂ v (ContinuousLinearMap.adjoint K (X (K v))) = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem branch_mass (hu : IsometrySeries u) (hx : |x| ≤ 1) (v : E) :
    ∑ o : Out, ‖result u x o v‖^2 = 4 * ‖v‖^2 := by
  have h := congrArg (expect v) (result_total hu hx)
  simp only [map_sum, expect_effect, expect_one, map_smul, smul_eq_mul] at h
  exact_mod_cast h

theorem expect_selected (s : Bool) (hu : Controlled u R) (hx : |x| ≤ 1) (X : Op E) (v : E) :
    expect v (value (selected s u) x X) =
    (4:ℂ)⁻¹ * ∑ o : Out, record s o * expect (result u x o v) X := by
  rw [value_selected s hu hx]
  simp only [map_sum, expect_effect, map_smul, smul_eq_mul]


end QuantumLearning.Control.Probe
end

end Papers.quantum_learning_and_measurement
