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

public import Papers.quantum_learning_and_measurement.StopBridgeArcFamily

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

/-- Fields of `Schur` for the companion construction: `bounded`. -/
structure Schur (f : ℂ → ℂ) : Prop extends Rooted f where
  /-- `Schur.bounded` has type `∀ z, ‖z‖ = 1 → ‖f z‖ ≤ 1`. -/
  bounded : ∀ z, ‖z‖ = 1 → ‖f z‖ ≤ 1

/-- `information` is given by `weighted (fun t => cost (B t))`. -/
def information (B : ℝ → ℝ) := weighted (fun t => cost (B t))

namespace Schur
variable (h : Schur f)
include h

theorem family : Family (fun _ : Unit => (1:ℝ)) (fun _ => f) := by
  refine ⟨fun _ => zero_le_one,fun _ => h.toRooted,.of_forall fun t => ?_⟩
  simpa [charge] using neg_nonneg.mpr (log_nonpos (norm_nonneg _) (h.bounded _ (circle_norm t)))

theorem derivative_nonneg : 0 ≤ (deriv f 1).re := by
  simpa [budget] using h.family.budget_nonnegative

theorem inequality {B : ℝ → ℝ} (hb : ∀ t, ‖f (circle t)‖ ≤ B t) :
    information B ≤ ENNReal.ofReal (deriv f 1).re := by
  have hh : weighted (fun t => ENNReal.ofReal (-log ‖f (circle t)‖)) ≤
      ENNReal.ofReal (deriv f 1).re := by
    simpa [charge,budget] using h.family.inequality
  refine (weighted_mono ?_).trans hh
  filter_upwards [h.boundary_cost] with t ht
  exact (cost_antitone (norm_nonneg _) (hb t)).trans_eq ht

theorem sharp (hn : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0) :
    information (fun t => ‖f (circle t)‖) = ENNReal.ofReal (deriv f 1).re := by
  refine le_antisymm (h.inequality fun _ => le_rfl) ?_
  refine weighted_lower (fun t ht => by simp only [at_anchor ht,h.anchor,norm_one,
      cost_one]) h.limit ?_
  filter_upwards [band_eventual] with r hr
  have hi : Integrable (fun t => radial r t * -log ‖f (circle t)‖) angles := by
    simp only [mul_neg]
    exact (radial_integrable hr h.analytic.log_integrable).neg
  have hp : 0 ≤ᵐ[angles] (fun t => -log ‖f (circle t)‖) :=
    .of_forall fun t => neg_nonneg.mpr (log_nonpos (norm_nonneg _) (h.bounded _ (circle_norm t)))
  refine le_trans ?_ (approached_mono r h.boundary_cost.symm.le)
  rw [approached_integral hr hp hi]
  simp only [mul_neg,integral_neg,log_integral hr,rate,neg_div,root_free h.analytic hr.ball hn]
  exact le_rfl

end Schur
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
