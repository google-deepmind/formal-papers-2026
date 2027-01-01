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

public import Papers.quantum_learning_and_measurement.StopBridgeBinaryOrder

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

/-- `reliable` is given by `(p = 1 ∧ 0 < η ∧ η < 1) ∨ (1-η ≤ p ∧ 0 < η ∧ η ≤ 1/3)`. -/
def reliable (p η : ℝ) :=
  (p = 1 ∧ 0 < η ∧ η < 1) ∨ (1-η ≤ p ∧ 0 < η ∧ η ≤ 1/3)

theorem reliable.interior (h : reliable p η) : η ∈ Set.Ioo (0:ℝ) 1 := by
  rcases h with ⟨_,he,he'⟩ | ⟨_,he,he'⟩
  · exact ⟨he,he'⟩
  exact ⟨he,by linarith⟩

theorem reliable.strict (h : reliable p η) : η < p := by
  rcases h with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> linarith

theorem log_error (he : 0 < η) (he' : η ≤ 1 / 3) :
    log (1/η) ≤ 6 * binary (1-η) η := by
  have hi : η ∈ Set.Ioo (0:ℝ) 1 := ⟨he,by linarith⟩
  have hp : 0 < 1-η := sub_pos.mpr hi.2
  have hv : 1/η ≤ ((1-η)/η)^2 := by
    field_simp
    nlinarith
  have hl := log_le_log (by positivity) hv
  rw [log_pow] at hl
  push_cast at hl
  have hu := log_nonneg ((one_le_div he).mpr (show η ≤ 1-η by linarith))
  rw [binary_two hi]
  nlinarith only [hl,mul_nonneg hu (show 0 ≤ 1-3*η by linarith)]

theorem reliable.log_loss (h : reliable p η) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    log (1/η) ≤ 6 * binary p η := by
  have hi := h.interior
  rcases h with ⟨rfl,he,he'⟩ | ⟨ha,he,he'⟩
  · rw [binary_perfect]
    linarith [log_nonneg ((one_le_div he).mpr he'.le)]
  exact (log_error he he').trans (mul_le_mul_of_nonneg_left
    (binary_target hp ⟨by linarith,by linarith⟩ hi (by linarith) ha) (by norm_num))

theorem decision_log (hp : Law P) (hq : Law Q) {T : X → ℝ}
    (hT : ∀ x, T x ∈ Set.Icc (0 : ℝ) 1) (he : reliable (accept P T) η)
    (ha : accept Q T ≤ η) :
    ENNReal.ofReal (log (1/η)/6) ≤ divergence P Q := by
  refine le_trans ?_ (decision_lower hp hq hT he.interior ha he.strict.le)
  exact ENNReal.ofReal_le_ofReal (by linarith [he.log_loss (hp.accept_mem hT)])

end Transcript
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
