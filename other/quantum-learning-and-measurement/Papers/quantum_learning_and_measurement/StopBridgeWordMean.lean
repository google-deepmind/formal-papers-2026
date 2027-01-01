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

public import Papers.quantum_learning_and_measurement.StopBridgeWordPower

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

namespace Short

variable {S : Type} [Fintype S]

variable {C : Y → S → ℂ} {E : Y → S → ℕ}

/-- `moment` is given by `∑ s, (conj (∑ i, c i) * c s).re * e s`. -/
def moment (c : S → ℂ) (e : S → ℕ) :=
  ∑ s, (conj (∑ i, c i) * c s).re * e s

theorem mean_mul (a : ℝ) (f : ℂ → ℝ) :
    circleAverage (fun z => a * f z) 0 1 = a * circleAverage f 0 1 :=
  circleAverage_fun_smul (a:=a) (f:=f)

theorem energy_integrable (c : S → ℂ) (e : S → ℕ) :
    CircleIntegrable (energy c e) 0 1 := by
  apply ContinuousOn.circleIntegrable'
  apply Continuous.continuousOn
  unfold energy geo
  fun_prop

theorem energy_mean (c : S → ℂ) (e : S → ℕ) : circleAverage (energy c e) 0 1 = moment c e := by
  have hi (s : S) : CircleIntegrable
      (fun z => (conj (∑ i, c i) * c s).re * ‖geo (e s) z‖^2) 0 1 := by
    apply ContinuousOn.circleIntegrable'
    apply Continuous.continuousOn
    unfold geo
    fun_prop
  unfold energy
  rw [circleAverage_fun_sum (fun s _ => hi s)]
  exact sum_congr rfl fun s _ => by
    rw [mean_mul _ (fun z => ‖geo (e s) z‖^2),geo_parseval]

theorem pair_normalized
    (ha : ∑ y, ‖∑ i, C y i‖ ^ 2 = 1)
    (hu : ∀ z, ‖z‖ = 1 → ∑ y, ‖response (C y) (E y) z‖ ^ 2 = 1)
    (hz : ‖z‖ = 1) (hn : z ≠ 1) :
    (∑ y, (‖quotient (C y) (E y) z‖^2 + ‖quotient (C y) (E y) (conj z)‖^2)) =
      2 * ∑ y, energy (C y) (E y) z := by
  have hh := sum_congr (s₁:=univ) rfl (fun y _ => pair_row (C y) (E y) hz)
  simp only [← Finset.sum_mul,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,ha,
    hu z hz,hu (conj z) (by rw [Complex.norm_conj,hz])] at hh
  apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)))
  rw [sum_add_distrib,hh]
  ring

theorem pair_average
    (ha : ∑ y, ‖∑ i, C y i‖ ^ 2 = 1)
    (hu : ∀ z, ‖z‖ = 1 → ∑ y, ‖response (C y) (E y) z‖ ^ 2 = 1) :
    circleAverage (fun z => ∑ y, (‖quotient (C y) (E y) z‖^2 +
      ‖quotient (C y) (E y) (conj z)‖^2)) 0 1 =
      2 * ∑ y, moment (C y) (E y) := by
  have he : circleAverage (fun z => 2 * ∑ y, energy (C y) (E y) z) 0 1 =
      2 * ∑ y, moment (C y) (E y) := by
    rw [mean_mul _ (fun z => ∑ y, energy (C y) (E y) z),
      circleAverage_fun_sum (fun y _ => energy_integrable (C y) (E y))]
    simp only [energy_mean]
  refine Eq.trans (circleAverage_congr_codiscreteWithin ?_ one_ne_zero) he
  filter_upwards [self_mem_codiscreteWithin _,compl_singleton_mem_codiscreteWithin (1:ℂ)]
    with z hz hn
  rw [mem_sphere,dist_zero_right,abs_one] at hz
  exact pair_normalized ha hu hz hn

end Short
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
