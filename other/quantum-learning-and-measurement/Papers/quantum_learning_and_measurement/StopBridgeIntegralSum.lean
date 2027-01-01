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

public import Papers.quantum_learning_and_measurement.StopBridgeExponentialDisk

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

theorem kl_measurable {T : Type*} [MeasurableSpace T] {p q : T → ℝ}
    (hp : Measurable p) (hq : Measurable q) : Measurable fun t => klTerm (p t) (q t) := by
  unfold klTerm
  exact Measurable.ite (measurableSet_eq_fun hp measurable_const) hq.ennreal_ofReal
    (Measurable.ite (measurableSet_eq_fun hq measurable_const) measurable_const
      ((((hp.mul (hp.div hq).log).sub hp).add hq).ennreal_ofReal))

theorem divergence_measurable {T : Type*} [MeasurableSpace T] {p q : T → Y → ℝ}
    (hp : ∀ y, Measurable fun t => p t y) (hq : ∀ y, Measurable fun t => q t y) :
    Measurable fun t => divergence (p t) (q t) :=
  Finset.measurable_sum _ fun y _ => kl_measurable (hp y) (hq y)

theorem rim_continuous : Continuous rim :=
  continuous_const.mul circle_continuous

theorem target_sum {G : Y → ℂ → ℝ≥0∞} (hm : ∀ y, Measurable (G y)) :
    targetIntegral (fun w => ∑ y, G y w) = ∑ y, targetIntegral (G y) :=
  lintegral_finsetSum _ fun y _ => (hm y).comp Complex.measurable_ofReal

theorem boundary_sum {G : Y → ℂ → ℝ≥0∞} (hm : ∀ y, Measurable (G y)) :
    boundaryIntegral (fun w => ∑ y, G y w) = ∑ y, boundaryIntegral (G y) := by
  unfold boundaryIntegral
  rw [lintegral_finsetSum (f:=fun y (t:ℝ) => G y t) _ (fun y _ =>
      (hm y).comp Complex.measurable_ofReal),
    lintegral_finsetSum (f:=fun y t => G y (rim t)) _ (fun y _ =>
        (hm y).comp rim_continuous.measurable),
    Finset.mul_sum,sum_add_distrib]

theorem excess_measurable (a : ℂ) (hf : Measurable f) :
    Measurable fun w => ENNReal.ofReal (‖f w - a‖^2) :=
  ((hf.sub measurable_const).norm.pow_const (2:ℕ)).ennreal_ofReal

theorem difference_measurable (a : ℂ) (hf : Measurable f) :
    Measurable (difference a f) :=
  (((hf.sub measurable_const).norm.pow_const (2:ℕ)).div
    (measurable_id.norm.pow_const (2:ℕ))).ennreal_ofReal

theorem penalty_measurable (a : ℂ) (hf : Measurable f) : Measurable (penalty a f) :=
  kl_measurable measurable_const (hf.norm.pow_const (2:ℕ))

end Average
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
