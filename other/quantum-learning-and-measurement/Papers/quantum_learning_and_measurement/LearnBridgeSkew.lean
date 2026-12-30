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

public import Papers.quantum_learning_and_measurement.LearnBridgeTimeTriangle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Adjoint integration and skew-adjoint generators
-/

open MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series Probe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : ℝ → Op E} {l r t a x : ℝ} {m n : ℕ}

/-- `Skew` is given by `∀ t, star (F t) = -F t`. -/
def Skew (F : ℝ → Op E) := ∀ t, star (F t) = -F t

/-- `dagger` in adjoint integration and skew-adjoint generators. -/
def dagger : Op E →L⋆[ℂ] Op E :=
  (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := E) (F :=
      E)).toContinuousLinearEquiv.toContinuousLinearMap

theorem star_integral {μ : Measure ℝ} (hf : Integrable F μ) :
    star (∫ t, F t ∂μ) = ∫ t, star (F t) ∂μ := by
  have hc : ∀ (r : ℝ) (z : ℂ), conj (r • z) = r • conj z := by
    intro r z
    simp [Complex.real_smul]
  exact (ContinuousLinearMap.integral_comp_commSL hc dagger hf).symm

theorem star_iter (h : Generator F a) (l r : ℝ) (n : ℕ) :
    star (iter F l (n+1) r) = ∫ s in Ico l r, star (F s * iter F l n s) := by
  rw [iter, star_integral (h.integrable l r n)]

/-- `flux` is given by `∫ s in Ico l r, star (iter F l m s) * F s * iter F l n s`. -/
def flux (F : ℝ → Op E) (l r : ℝ) (m n : ℕ) :=
  ∫ s in Ico l r, star (iter F l m s) * F s * iter F l n s

theorem flux_zero (F : ℝ → Op E) (l r : ℝ) (n : ℕ) :
    iter F l (n+1) r = flux F l r 0 n := by
  simp only [flux, iter, star_one, one_mul]

theorem flux_last (h : Generator F a) (hs : Skew F) (l r : ℝ) (m : ℕ) :
    star (iter F l (m+1) r) = -flux F l r m 0 := by
  rw [star_iter h]
  simp only [flux, star_mul, hs _, mul_neg, iter, mul_one, integral_neg]


end QuantumLearning.Control.Volterra
end

end Papers.quantum_learning_and_measurement
