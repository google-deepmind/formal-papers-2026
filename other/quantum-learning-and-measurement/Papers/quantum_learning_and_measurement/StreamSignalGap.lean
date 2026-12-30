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

public import Papers.quantum_learning_and_measurement.StreamSignalOdd

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Interference from midpoint-normalized factors

A common scale u multiplies every contrast, although the denominator
1 + u yᵢ depends on the site. The lower bound keeps the norm of the
complex sum, retaining all cancellations between different sites.
-/

noncomputable section
namespace Phase.Stream

variable {ι : Type} {I : Finset ι} {x : ι → ℂ} {y : ι → ℝ} {u r : ℝ}

/-- `signalLoss` is given by `r ^ 2 / (24 * (1 - r ^ 2 / 80))`. -/
def signalLoss (r : ℝ) := r ^ 2 / (24 * (1 - r ^ 2 / 80))

/-- `signalGap` is given by `‖(∏ i ∈ I, (1 + (u : ℂ) * x i / 2) / ((1 + u * y i : ℝ) : ℂ)) - ∏ i ∈
I, (1 - (u : ℂ) * x i / 2) / ((1 + u * y i : ℝ) : ℂ)‖ / 2`. -/
def signalGap (I : Finset ι) (x : ι → ℂ) (y : ι → ℝ) (u : ℝ) :=
  ‖(∏ i ∈ I, (1 + (u : ℂ) * x i / 2) / ((1 + u * y i : ℝ) : ℂ)) -
    ∏ i ∈ I, (1 - (u : ℂ) * x i / 2) / ((1 + u * y i : ℝ) : ℂ)‖ / 2

theorem signal_visibility (I : Finset ι) (hy : ∀ i, 0 ≤ y i) (hu : 0 ≤ u) :
    0 < ∏ i ∈ I, (1 + u * y i) ∧
    (∏ i ∈ I, (1 + u * y i)) ≤ Real.exp (u * ∑ i ∈ I, y i) := by
  have hp (i : ι) : 0 < 1 + u * y i := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hu (hy i))
  rw [Finset.mul_sum, Real.exp_sum]
  exact ⟨Finset.prod_pos fun i _ => hp i,Finset.prod_le_prod₀ (fun i _ => (hp i).le)
    (fun i _ => (add_comm _ _).trans_le (Real.add_one_le_exp _))⟩

lemma signal_gap_eq (I : Finset ι) (x : ι → ℂ) (hy : ∀ i, 0 ≤ y i) (hu : 0 ≤ u) :
    signalGap I x y u =
      ‖oddProduct I (fun i => (u : ℂ) * x i / 2)‖ / ∏ i ∈ I, (1 + u * y i) := by
  rw [signalGap, oddProduct, Finset.prod_div_distrib, Finset.prod_div_distrib,
    ← sub_div, ← Complex.ofReal_prod, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (signal_visibility I hy hu).1, norm_div, Complex.norm_ofNat, div_right_comm]

/-- The odd-product estimate with an optional upper bound r on u times
the sum of absolute contrasts. The bracket may have either sign. -/
theorem signal_odd (I : Finset ι) (x : ι → ℂ) (hy : ∀ i, 0 ≤ y i) (hu : 0 ≤ u)
    (hr : u * (∑ i ∈ I, ‖x i‖) ≤ r) (hr' : r ≤ 21 / 20) :
    u * Real.exp (-(u * ∑ i ∈ I, y i)) / 2 *
      (‖∑ i ∈ I, x i‖ - (∑ i ∈ I, ‖x i‖) * signalLoss r) ≤ signalGap I x y u := by
  let z := fun i => (u : ℂ) * x i / 2
  have hs : (∑ i ∈ I, ‖z i‖) = u * (∑ i ∈ I, ‖x i‖) / 2 := by
    simp only [z, norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hu, Finset.mul_sum, Finset.sum_div]
  have hv : ‖∑ i ∈ I, z i‖ = u * ‖∑ i ∈ I, x i‖ / 2 := by
    simp only [z, ← Finset.sum_div, ← Finset.mul_sum, norm_div, Complex.norm_ofNat,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]
  have h := odd_product_lower (r := r/2) I z (by rw [hs]; linarith only [hr])
    (by linarith only [hr'])
  have hl : (r/2) ^ 2 / (6 * (1 - (r/2) ^ 2 / 20)) = signalLoss r := by
    rw [signalLoss, div_pow, div_div]
    congr 1
    ring
  rw [hs, hv, hl] at h
  obtain ⟨hp,hd⟩ := signal_visibility I hy hu
  rw [signal_gap_eq I x hy hu]
  calc
    _ = Real.exp (-(u * ∑ i ∈ I, y i)) *
        (u * ‖∑ i ∈ I, x i‖ / 2 - u * (∑ i ∈ I, ‖x i‖) / 2 * signalLoss r) := by ring
    _ ≤ Real.exp (-(u * ∑ i ∈ I, y i)) * ‖oddProduct I z‖ :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = ‖oddProduct I z‖ / Real.exp (u * ∑ i ∈ I, y i) := by rw [Real.exp_neg, inv_mul_eq_div]
    _ ≤ _ := div_le_div_of_nonneg_left (norm_nonneg _) hp hd


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
