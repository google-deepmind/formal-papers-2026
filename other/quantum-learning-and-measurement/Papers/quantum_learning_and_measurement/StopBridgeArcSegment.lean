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

public import Papers.quantum_learning_and_measurement.StopBridgeShiftSharp

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

/-- `aperture` is given by `0 < r ∧ r ≤ π/2`. -/
def aperture (r : ℝ) := 0 < r ∧ r ≤ π/2

/-- `segment` is given by `Set.Ioc (2*r) (2*π-2*r)`. -/
def segment (r : ℝ) := Set.Ioc (2*r) (2*π-2*r)

theorem aperture.ordered (hr : aperture r) : 2*r ≤ 2*π-2*r := by
  linarith [hr.2]

theorem aperture.subset (hr : aperture r) : segment r ⊆ Set.Ioc 0 (2*π) := by
  exact Set.Ioc_subset_Ioc (by linarith [hr.1]) (by linarith [hr.1])

theorem gap_half (t : ℝ) : gap t = 2*sin (t/2)^2 := by
  have hc := cos_two_mul' (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
  unfold gap
  linarith [sin_sq_add_cos_sq (t/2)]

theorem chord_sq (t : ℝ) : ‖circle t - 1‖^2 = 4*sin (t/2)^2 := by
  have hh := denominator t 1
  rw [Complex.ofReal_one,gap_half] at hh
  linarith

theorem chord (ht : t ∈ Set.Icc 0 (2 * π)) : ‖circle t - 1‖ = 2*sin (t/2) := by
  have hs := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t/2 by linarith [ht.1]) (by linarith [ht.2])
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [chord_sq]
  ring

theorem aperture.qualifies (hr : aperture r) (ht : t ∈ segment r) :
    2*sin r ≤ ‖circle t - 1‖ := by
  rw [chord (Set.Ioc_subset_Icc_self (hr.subset ht))]
  obtain ⟨ha,hb⟩ := ht
  have h : -(π / 2) ≤ r := by linarith [pi_pos,hr.1]
  rcases le_total (t/2) (π/2) with ht | ht
  · exact mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two h ht (by linarith)) (by
      norm_num)
  nth_rw 1 [← sin_pi_sub (t/2)]
  exact mul_le_mul_of_nonneg_left
    (sin_le_sin_of_le_of_le_pi_div_two h (by linarith) (by linarith)) (by norm_num)

theorem segment_far (ht : t ∈ segment (π / 4)) : cos t ≤ 0 := by
  exact cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2])

end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
