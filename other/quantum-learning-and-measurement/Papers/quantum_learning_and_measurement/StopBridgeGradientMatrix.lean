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

public import Papers.quantum_learning_and_measurement.StopBridgeGradientReference

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace Gradient
open StopHull StopTail
variable {E α β Ω ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Ω]
  {X : E → Mat α} {Y : E → Mat β} {P : Ω → E → ℝ} {Z : Ω → ℝ}
  {g : E →L[ℝ] ℝ} {T : Layout E}
open Reference
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  (R : Reference (ℝ × (κ → ℝ)) Ω)
/-- `basis` is given by `(0,Pi.single j 1)`. -/
def basis (j : κ) : ℝ × (κ → ℝ) := (0,Pi.single j 1)

/-- `fisher` is given by `Matrix.of fun i j => R.form (basis i) (basis j)`. -/
def fisher : Matrix κ κ ℝ := Matrix.of fun i j => R.form (basis i) (basis j)

theorem expansion (u : κ → ℝ) : (∑ j, u j • basis j) = (0,u) := by
  apply Prod.ext
  · change ContinuousLinearMap.fst ℝ ℝ (κ → ℝ) (∑ j, u j • basis j) = 0
    rw [map_sum]
    simp [basis]
  · change ContinuousLinearMap.snd ℝ ℝ (κ → ℝ) (∑ j, u j • basis j) = u
    rw [map_sum]
    ext i
    simp [basis,Finset.sum_apply,Pi.single_apply]

theorem coordinates (v : ℝ × (κ → ℝ)) (u : κ → ℝ) :
    R.form v (0,u) = ∑ j, R.form v (basis j) * u j := by
  conv_lhs => rw [← expansion u]
  simp only [Reference.form,map_sum,map_smul,smul_eq_mul,Finset.mul_sum,Finset.sum_div,
    Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq κ] in
theorem symmetric (v w : ℝ × (κ → ℝ)) : R.form v w = R.form w v :=
  sum_congr rfl fun _ _ => by rw [mul_comm]

theorem mulVec (u : κ → ℝ) (i : κ) : (fisher R *ᵥ u) i = R.form (basis i) (0,u) :=
  (coordinates R _ _).symm

theorem quadratic (u : κ → ℝ) : R.info (0,u) = u ⬝ᵥ (fisher R *ᵥ u) := by
  rw [Reference.info,coordinates,dotProduct]
  exact sum_congr rfl fun j _ => by rw [mulVec,symmetric,mul_comm]

theorem kernel (u : κ → ℝ) : fisher R *ᵥ u = 0 ↔ R.info (0,u) = 0 := by
  constructor
  · intro h
    rw [quadratic,h,dotProduct_zero]
  intro h
  funext i
  rw [mulVec,symmetric]
  exact (R.nullspace _).mp h _

end Gradient
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
