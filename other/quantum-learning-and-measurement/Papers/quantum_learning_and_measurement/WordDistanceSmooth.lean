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

public import Papers.quantum_learning_and_measurement.WordDistanceLength

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Derivative of a regularized square-root projection
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


open Receiver.Decision
variable {A : Type} [Fintype A] {p : A → ℝ → ℝ} {e t r : ℝ}

/-- `projection` is given by `∑ i, w i * Real.sqrt (p i t + e)`. -/
def projection (p : A → ℝ → ℝ) (w : A → ℝ) (e t : ℝ) :=
  ∑ i, w i * Real.sqrt (p i t + e)

/-- `component` is given by `deriv (p i) t / (2 * Real.sqrt (p i t + e))`. -/
def component (p : A → ℝ → ℝ) (e t : ℝ) (i : A) :=
  deriv (p i) t / (2 * Real.sqrt (p i t + e))

/-- `velocity` is given by `∑ i, w i * component p e t i`. -/
def velocity (p : A → ℝ → ℝ) (w : A → ℝ) (e t : ℝ) :=
  ∑ i, w i * component p e t i

/-- `info` is given by `∑ i, if 0 < p i t then deriv (p i) t ^ 2 / p i t else 0`. -/
def info (p : A → ℝ → ℝ) (t : ℝ) :=
  ∑ i, if 0 < p i t then deriv (p i) t ^ 2 / p i t else 0

theorem projection_deriv (hp : ∀ i, 0 ≤ p i t)
    (hd : ∀ i, Differentiable ℝ (p i)) (he : 0 < e) (w : A → ℝ) :
    HasDerivAt (projection p w e) (velocity p w e t) t := by
  have hv (i : A) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun u => w i * Real.sqrt (p i u + e)) (w i * component p e t i) t :=
    ((((hd i t).hasDerivAt.add_const e).sqrt (add_pos_of_nonneg_of_pos (hp i) he).ne').const_mul (w
        i))
  unfold velocity
  convert HasDerivAt.sum hv using 1
  funext x
  rw [Finset.sum_apply]
  rfl

theorem velocity_le (hp : ∀ i, 0 ≤ p i t) (hz : ∀ i, p i t = 0 → deriv (p i) t = 0)
    (he : 0 < e) (w : A → ℝ) :
    velocity p w e t ^ 2 ≤ (∑ i, w i ^ 2) * (info p t / 4) := by
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ w (component p e t)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [info,Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => smooth_square (hp i) he (hz i)

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
