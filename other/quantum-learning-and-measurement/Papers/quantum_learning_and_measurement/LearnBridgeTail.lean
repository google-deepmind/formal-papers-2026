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

public import Papers.quantum_learning_and_measurement.LearnBridgeExpectation
public import Papers.quantum_learning_and_measurement.LearnBridgeBernstein

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The stated directional tail for the average of unit-direction estimates
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  {n t : ℕ} {x : ℝ} {Q ρ : Mat D} {v : Vec D}

/-- `blockAverage` is given by `((n:ℝ) * t)⁻¹ • ∑ j, w j`. -/
def blockAverage (t : ℕ) (w : Fin n → Mat D) := ((n:ℝ) * t)⁻¹ • ∑ j, w j

omit [Nonempty D] [DecidableEq D] [Fintype D] in
theorem average_formula (t : ℕ) (w : Fin n → Mat D) :
    blockAverage t w = (n:ℝ)⁻¹ • ∑ j, unitEstimator t (w j) := by
  rw [blockAverage, mul_inv, ← smul_smul, Finset.smul_sum]
  rfl

omit [Nonempty D] in
omit [DecidableEq D] in
theorem average_score (Q ρ : Mat D) (hn : 0 < n) (ht : 0 < t) (w : Fin n → Mat D) :
    (n:ℝ) * t * mass Q (blockAverage t w - ρ) = ∑ j, (mass Q (w j) - t * mass Q ρ) := by
  classical
  have h : (n:ℝ) * t ≠ 0 := by positivity
  rw [mass_comm, mass_sub, blockAverage, mass_smul, mass_sum, mul_sub, mul_inv_cancel_left₀ h]
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [mass_comm Q]
  rw [mul_assoc]

theorem scale_tail {p n t x : ℝ} (hn : 0 < n) (ht : 0 < t) :
    n*t * (8 * (Real.sqrt (x * (p + (Real.sqrt t)⁻¹) / (n*t)) + x / (n*t))) =
      8 * (Real.sqrt (x * (n * (Real.sqrt t + t*p))) + x) := by
  have hN : 0 < n*t := by positivity
  have he : t * (Real.sqrt t)⁻¹ = Real.sqrt t := by
    rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr ht).ne',
      ← sq, Real.sq_sqrt ht.le]
  rw [mul_left_comm, mul_add (n*t), mul_div_cancel₀ _ hN.ne']
  congr 2
  rw [← Real.sqrt_sq hN.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN.le]
  congr 1
  rw [sq, mul_assoc, mul_div_cancel₀ _ hN.ne']
  linear_combination n*x*he

theorem directional_tail (hn : 0 < n) (ht : 0 < t) (hρ : Mixed ρ) (hv : ‖v‖ = 1)
    (hx : 0 < x) :
    (Measure.pi (fun _ : Fin n => reportLaw t ρ)).real
      {w | 8 * (Real.sqrt (x * (mass (ray v) ρ + (Real.sqrt t)⁻¹) / ((n:ℝ)*t)) +
        x / ((n:ℝ)*t)) < |mass (ray v) (blockAverage t w - ρ)|} ≤ 2 * Real.exp (-x) := by
  have hpρ := reportLaw_prob ht hρ
  have hp := (event_bounds (ray_projection hv) hρ).1
  let f := fun H : Mat D => mass (ray v) H - t * mass (ray v) ρ
  have h := bernstein_iid (μ := reportLaw t ρ) (f := f) hx
    (show 0 ≤ Real.sqrt t + t * mass (ray v) ρ by positivity)
    (fun s hs => ⟨reportLaw_int t hρ (centeredExp_continuous t (ray v) ρ s),
      reportLaw_mgf ht hρ hv hs⟩) n
  apply le_trans (measureReal_mono ?_) h
  intro w hw
  have hn' : 0 < (n:ℝ) := by positivity
  have ht' : 0 < (t:ℝ) := by positivity
  simp only [Set.mem_ofPred_eq, f] at hw ⊢
  have hl := mul_lt_mul_of_pos_left hw (mul_pos hn' ht')
  rw [scale_tail hn' ht'] at hl
  rw [← average_score _ _ hn ht, abs_mul, abs_of_pos (mul_pos hn' ht')]
  exact hl


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
