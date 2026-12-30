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

public import Papers.quantum_learning_and_measurement.StopBridgeArcDerivative

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

theorem at_anchor (ht : gap t = 0) : circle t = 1 := by
  have hh := denominator t 1
  rw [Complex.ofReal_one,ht] at hh
  have he : ‖circle t - 1‖^2 = 0 := by simpa using hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

theorem Rooted.finite (h : Rooted f) :
    (closedBall (0:ℂ) 1 \ {z | f z ≠ 0}).Finite := by
  apply (isCompact_closedBall _ _).finite_sdiff_of_mem_codiscreteWithin
  rcases AnalyticOnNhd.eqOn_zero_or_eventually_ne_zero_of_preconnected
      h.analytic isPreconnected_closedBall with hf | hf
  · have hh : f 1 = 0 := hf one_in
    exact (one_ne_zero (h.anchor.symm.trans hh)).elim
  exact hf

theorem Rooted.nonzero_ae (h : Rooted f) : ∀ᵐ t ∂angles, f (circle t) ≠ 0 := by
  refine ae_restrict_of_ae ?_
  rw [ae_iff]
  refine measure_mono_null ?_
    ((h.finite.countable.preimage_circleMap 0 (show (1:ℝ) ≠ 0 from one_ne_zero)).measure_zero
        volume)
  exact fun t ht => ⟨sphere_subset_closedBall (circle_sphere t),ht⟩

/-- `cost` is given by `if b = 0 then ⊤ else ENNReal.ofReal (-log b)`. -/
def cost (b : ℝ) : ℝ≥0∞ := if b = 0 then ⊤ else ENNReal.ofReal (-log b)

theorem cost_zero : cost 0 = ⊤ := by simp [cost]
theorem cost_one : cost 1 = 0 := by simp [cost]

theorem cost_measurable : Measurable cost :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    measurable_id.log.neg.ennreal_ofReal

theorem cost_antitone (ha : 0 ≤ a) (hab : a ≤ b) : cost b ≤ cost a := by
  rcases ha.eq_or_lt with hh | hh
  · rw [← hh,cost_zero]
    exact le_top
  rw [cost,ite_eq_right (hh.trans_le hab).ne',cost,ite_eq_right hh.ne']
  exact ENNReal.ofReal_le_ofReal (neg_le_neg (log_le_log hh hab))

theorem cost_log (ha : 0 < a) : cost a = ENNReal.ofReal (log (1/a)) := by
  rw [cost,ite_eq_right ha.ne',one_div,log_inv]

theorem Rooted.boundary_cost (h : Rooted f) :
    (fun t => cost ‖f (circle t)‖) =ᵐ[angles]
      (fun t => ENNReal.ofReal (-log ‖f (circle t)‖)) := by
  filter_upwards [h.nonzero_ae] with t ht
  exact ite_eq_right (norm_ne_zero_iff.mpr ht)

end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
