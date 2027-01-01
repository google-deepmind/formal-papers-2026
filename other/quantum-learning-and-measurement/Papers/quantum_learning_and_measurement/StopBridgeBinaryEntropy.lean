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

public import Papers.quantum_learning_and_measurement.StopBridgeEntropyProcess

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
namespace Transcript

variable {X Y : Type} [Fintype X] [Fintype Y]
    {P Q : X → ℝ} {R S : Y → ℝ} {p q d η : ℝ}

/-- `binary` is given by `p * log p - p * log q + ((1-p) * log (1-p) - (1-p) * log (1-q))`. -/
def binary (p q : ℝ) :=
  p * log p - p * log q + ((1-p) * log (1-p) - (1-p) * log (1-q))

theorem binary_continuous (q : ℝ) : Continuous (fun p => binary p q) := by
  have hh := continuous_mul_log.comp (continuous_const (y:=(1:ℝ)) |>.sub continuous_id)
  exact (continuous_mul_log.sub (continuous_id.mul continuous_const)).add
    (hh.sub ((continuous_const.sub continuous_id).mul continuous_const))

theorem mass_log (p : ℝ) (hq : 0 < q) :
    p * log (p/q) = p * log p - p * log q := by
  by_cases hp : p = 0
  · simp [hp]
  rw [log_div hp hq.ne',mul_sub]

theorem binary_sum (p : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ i, coin p i * log (coin p i / coin q i)) = binary p q := by
  rw [Fintype.sum_bool]
  exact congrArg₂ (·+·) (mass_log p hq.1) (mass_log (1-p) (sub_pos.mpr hq.2))

theorem coin_supported (p : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Supported (coin p) (coin q) := by
  rintro (_|_) _
  · exact sub_pos.mpr hq.2
  exact hq.1

theorem binary_value (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    divergence (coin p) (coin q) = ENNReal.ofReal (binary p q) := by
  rw [(coin_law hp).finite (coin_law (Set.Ioo_subset_Icc_self hq))
    (coin_supported p hq),binary_sum p hq]

theorem binary_nonneg (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ binary p q := by
  rw [← binary_sum p hq]
  exact (coin_law hp).nonnegative (coin_law (Set.Ioo_subset_Icc_self hq)) (coin_supported p hq)

theorem binary_perfect (η : ℝ) : binary 1 η = log (1/η) := by
  simp [binary]

theorem binary_two (he : η ∈ Set.Ioo (0 : ℝ) 1) :
    binary (1-η) η = (1-2*η) * log ((1-η)/η) := by
  rw [binary,sub_sub_cancel,log_div (sub_pos.mpr he.2).ne' he.1.ne']
  ring

end Transcript
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
