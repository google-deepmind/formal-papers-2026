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

public import Papers.quantum_learning_and_measurement.LearnBridgeFeedbackCalibration
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The pairing with an integrable test for a uniformly bounded scalar coefficient
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration.Subsequence

variable {I : Type} {Y : I → Type} [∀ i, MeasurableSpace (Y i)]
    {ν : ∀ i, Measure (Y i)} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {C : ℝ}

open scoped Classical in
/-- `test` is given by `∫ x, u x * f x ∂μ`. -/
def test (μ : Measure Ω) (u : Ω → ℂ) (f : Lp ℂ 1 μ) :=
  ∫ x, u x * f x ∂μ

open scoped Classical in
theorem integrable {u : Ω → ℂ} (hu : Measurable u) (hb : ∀ x, ‖u x‖ ≤ C)
    (f : Lp ℂ 1 μ) : Integrable (fun x => u x * f x) μ :=
  (L1.integrable_coeFn f).bdd_mul hu.aestronglyMeasurable (Eventually.of_forall hb)

open scoped Classical in
theorem bound {u : Ω → ℂ} (hb : ∀ x, ‖u x‖ ≤ C) (f : Lp ℂ 1 μ) :
    ‖test μ u f‖ ≤ C * ‖f‖ := by
  have he (x : Ω) : ‖u x * f x‖ ≤ C * ‖f x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  refine (norm_integral_le_of_norm_le ((L1.integrable_coeFn f).norm.const_mul C)
    (Eventually.of_forall he)).trans_eq ?_
  rw [integral_const_mul,L1.norm_eq_integral_norm]

open scoped Classical in
theorem change {u : Ω → ℂ} (hu : Measurable u) (hb : ∀ x, ‖u x‖ ≤ C)
    (f g : Lp ℂ 1 μ) : dist (test μ u f) (test μ u g) ≤ C * dist f g := by
  rw [dist_eq_norm,dist_eq_norm]
  refine le_trans (le_of_eq (congrArg norm ?_)) (bound hb (f-g))
  rw [test,test,test,← integral_sub (integrable hu hb f) (integrable hu hb g)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with x hx
  rw [hx,Pi.sub_apply,mul_sub]

open scoped Classical in
theorem complete {u : ℕ → Ω → ℂ} (hc : 0 ≤ C)
    (hu : ∀ n, Measurable (u n)) (hb : ∀ n x, ‖u n x‖ ≤ C)
    (f : Lp ℂ 1 μ) {D : ℕ → Lp ℂ 1 μ} (hd : DenseRange D)
    (ht : ∀ k, CauchySeq (fun n => test μ (u n) (D k))) :
    CauchySeq (fun n => test μ (u n) f) := by
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε he
  obtain ⟨k,hk⟩ := hd.exists_dist_lt f (show 0 < ε/3/(C+1) by positivity)
  have hv : C * dist f (D k) < ε/3 := by
    have hi := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hk
    linarith [dist_nonneg (x := f) (y := D k)]
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (ht k) (ε/3) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  refine (dist_triangle4 _ (test μ (u m) (D k)) (test μ (u n) (D k)) _).trans_lt ?_
  rw [dist_comm (test μ (u n) (D k)) (test μ (u n) f)]
  exact (add_lt_add (add_lt_add ((change (hu m) (hb m) _ _).trans_lt hv)
    (hN m hm n hn)) ((change (hu n) (hb n) _ _).trans_lt hv)).trans_eq (by ring)


end QuantumLearning.Calibration.Subsequence
end

end Papers.quantum_learning_and_measurement
