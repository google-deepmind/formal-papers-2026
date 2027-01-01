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

public import Papers.quantum_learning_and_measurement.StopBridgeSlopeBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset InnerProductSpace
namespace Average
open Local

variable {X Y : Type} [MeasurableSpace X] [Fintype Y]
    {μ : Measure X} {A : Y → ℂ} {B : X → Y → ℂ → ℂ} {K α : ℝ}

namespace Assumptions
variable (h : Assumptions μ A B K)
include h

variable [SFinite μ]

theorem energy_inside (hw : w ∈ ball (0 : ℂ) 1) :
    ∫⁻ x, energy A B x w ∂μ ≤ ENNReal.ofReal K := by
  let _ : SFinite angles := by unfold angles;infer_instance
  refine (lintegral_mono (μ:=μ) (h.pointwise_bound hw)).trans ?_
  have hm : Measurable fun p : X × ℝ =>
      ENNReal.ofReal (kernel w p.2) * energy A B p.1 (circle p.2) :=
    ((kernel_continuous hw).measurable.comp measurable_snd).ennreal_ofReal.mul
      (h.energy_measurable measurable_fst (circle_continuous.measurable.comp measurable_snd))
  unfold mean
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (lintegral_mono fun t => mul_le_mul' le_rfl (h.boundary_bound (circle_norm t))) ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,kernel_mass hw,one_mul]

theorem energy_disk (hw : w ∈ closedBall (0 : ℂ) 1) :
    ∫⁻ x, energy A B x w ∂μ ≤ ENNReal.ofReal K := by
  rw [mem_closedBall,dist_zero_right] at hw
  rcases hw.eq_or_lt with he | he
  · exact h.boundary_bound he
  exact h.energy_inside (by rwa [mem_ball,dist_zero_right])

theorem extension (hw : w ∈ closedBall (0 : ℂ) 1) :
    ∫⁻ x, ENNReal.ofReal (distance A B x w) ∂μ ≤ ENNReal.ofReal (K*‖w-1‖^2) := by
  simp only [h.distance_eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_comm K,
    ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul' le_rfl (h.energy_disk hw)

end Assumptions
end Average
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
