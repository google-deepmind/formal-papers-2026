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

public import Papers.quantum_learning_and_measurement.VectorHistory

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Classical Fisher trace of the actual adaptive output law

The entries use ordinary coordinate derivatives at the origin. Division
by zero in ℝ is zero, which omits zero-probability outcomes. For the
probability laws at issue their derivatives also vanish there.
-/

noncomputable section
namespace Phase.VectorMemory
open Matrix Module

variable {p k m d : ℕ} {H E : Type*} [Fintype H] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `partialAtZero` is given by `deriv (fun t : ℝ => P (Pi.single i t)) 0`. -/
def partialAtZero (P : Params p → ℝ) (i : Fin p) : ℝ :=
  deriv (fun t : ℝ => P (Pi.single i t)) 0

/-- `infoMatrix` is given by `Matrix.of fun i j => ∑ h, partialAtZero (P h) i * partialAtZero (P
h) j / P h 0`. -/
def infoMatrix (P : H → Params p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => ∑ h, partialAtZero (P h) i * partialAtZero (P h) j / P h 0

/-- `traceFI` is given by `(infoMatrix P).trace`. -/
def traceFI (P : H → Params p → ℝ) := (infoMatrix P).trace

lemma traceFI_eq (P : H → Params p → ℝ) :
    traceFI P = ∑ h, ∑ i, partialAtZero (P h) i ^ 2 / P h 0 := by
  simp only [traceFI, infoMatrix, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, sq]
  exact Finset.sum_comm

lemma partialAtZero_norm {X : Params p → E} {v : E} {i : Fin p}
    (h : HasDerivAt (fun t : ℝ => X (Pi.single i t)) v 0) :
    partialAtZero (fun θ => ‖X θ‖ ^ 2) i = slope (X 0) v := by
  simpa only [partialAtZero, Pi.single_zero] using (norm_sq_derivative h).deriv

theorem budget_trace {X : H → Params p → E} (hX : WithBudget k m X) :
    traceFI (fun h θ => ‖X h θ‖ ^ 2) ≤ 4 * f p k m := by
  obtain ⟨y, hy, hu⟩ := hX.derivatives
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 4))
  rw [traceFI_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [budget, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [partialAtZero_norm (X := X h) (hy h i)]
  exact slope_energy _ _

/-- Main upper bound on the refined adaptive law. -/
theorem adaptive_trace {H E : Type} [Fintype H] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (hd : finrank ℂ E ≤ d)
    {X : H → Params p → E} (hc : Adaptive p E m X) :
    traceFI (fun h θ => ‖X h θ‖ ^ 2) ≤ 4 * f p (min p (d-1)) m :=
  budget_trace (adaptive_budget hd hc)

end Phase.VectorMemory
end

end Papers.quantum_learning_and_measurement
