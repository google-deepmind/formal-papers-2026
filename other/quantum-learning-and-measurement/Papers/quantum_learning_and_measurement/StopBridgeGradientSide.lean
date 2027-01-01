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

public import Papers.quantum_learning_and_measurement.StopBridgeGradientKernel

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
open MeasurablePolicy.Secant.Menu (CompactMenus)
open MeasurablePolicy.Secant.Menu.Ordered.Feed (laboratory)
variable {I : Type} {σ : I → Segment (ℝ × (κ → ℝ))} (S : Declared.Schedules I)

theorem calibrated_solution (hr : ∀ i, DifferentiableAt ℝ (R.Q i) 0)
    (hb : R.Blind) (h : CompactMenus σ) :
    ∃ p, IsLeast (Set.range (objective R (S.value σ))) p ∧
      ((p = 0 ∧ variances (R.Adaptive (laboratory σ S)) (target (κ → ℝ)) = ∅) ∨
       (0 < p ∧ IsGreatest (precisions (R.Adaptive (laboratory σ S)) (target (κ → ℝ))) p ∧
         p ∈ precisions (Draw (R.Paired (S.simple σ))) (target (κ → ℝ)))) :=
  ⟨_,target_value R hb (S.supports σ),calibrated S R hr h target_nonzero⟩

theorem no_gain (hb : R.Blind) (σ : I → Segment (ℝ × (κ → ℝ))) :
    unitPrecision (target (κ → ℝ)) (fun v => R.info v + S.value σ v) =
      unitPrecision (target (κ → ℝ)) (S.value σ) ↔
    ∃ u, (∀ w, S.value σ (1,-u) ≤ S.value σ (1,-w)) ∧ fisher R *ᵥ u = 0 :=
  unchanged R hb (S.supports σ)

end Gradient
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
