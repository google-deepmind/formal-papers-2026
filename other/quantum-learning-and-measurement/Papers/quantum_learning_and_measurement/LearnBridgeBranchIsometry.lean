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

public import Papers.quantum_learning_and_measurement.LearnBridgeDilation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exactly normalized finite weighted Kraus stacks
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
open Readout Volterra
namespace Feedback

variable {l r b : ℝ} {ι : Type} [Fintype ι] {R U : ι → Type}
  [∀ i, NormedAddCommGroup (R i)] [∀ i, InnerProductSpace ℂ (R i)]
  [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℂ (U i)]
variable [CompleteSpace H]
  [CompleteSpace G]

variable (A : ι → H →L[ℂ] G) (w : ι → ℝ) (D : ι → Dilation G)
  (hw : ∀ i, 0 ≤ w i) (hA : ∑ i, w i • effect (A i) = (1 : Op H))

include hA in
theorem weighted_sq (u : H) : ∑ i, w i * ‖A i u‖^2 = ‖u‖^2 := by
  have he := congrArg (state u) hA
  simpa only [map_sum,map_smul,smul_eq_mul,state_effect,state_one] using he

/-- `weighted` is given by `enter fun i => (Real.sqrt (w i) : ℂ) • ((D
i).embed.toContinuousLinearMap.comp (A i))`. -/
def weighted : H →L[ℂ] Stack (fun i => (D i).R) :=
  enter fun i => (Real.sqrt (w i) : ℂ) •
    ((D i).embed.toContinuousLinearMap.comp (A i))

include hw hA in
theorem weighted_norm (u : H) : ‖weighted A w D u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,← weighted_sq A w hA]
  refine sum_congr rfl fun i _ => ?_
  change ‖(Real.sqrt (w i) : ℂ) • (D i).embed (A i u)‖^2 = _
  rw [norm_smul,LinearIsometry.norm_map,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hw i)]

/-- `retain` in exactly normalized finite weighted Kraus stacks. -/
def retain (hw : ∀ i, 0 ≤ w i) (hA : ∑ i, w i • effect (A i) = (1 : Op H)) :
    H →ₗᵢ[ℂ] Stack (fun i => (D i).R) where
  toLinearMap := (weighted A w D).toLinearMap
  norm_map' := weighted_norm A w D hw hA

include hw hA in
theorem retained_input (v : Joint E H) (i : ι) :
    send ((exitAt i).comp (retain A w D hw hA).toContinuousLinearMap) v =
      (Real.sqrt (w i) : ℂ) • send (D i).embed.toContinuousLinearMap (send (A i) v) := by
  rw [send_comp]
  exact DFunLike.congr_fun
    (map_smul (sendL (E := E)) (Real.sqrt (w i) : ℂ)
      ((D i).embed.toContinuousLinearMap.comp (A i))) v


end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
