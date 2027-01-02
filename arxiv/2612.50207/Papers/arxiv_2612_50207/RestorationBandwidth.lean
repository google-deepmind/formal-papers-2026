/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EdgeTruncationBandwidth
public import Papers.arxiv_2612_50207.EdgeConfinementRate
public import Papers.arxiv_2612_50207.Tuning
import Mathlib.Tactic

/-! # Negligibility of the restoration error at the bandwidth of Lemma C.3 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Filter
open scoped Topology

/-- The inverse of nηₙ tends to zero for every bandwidth allowed by Gaussian edge truncation. -/
theorem EdgeTruncationBandwidth.inv_sampleSize_mul_tendsTo_zero {η : ℕ → ℝ} {ε : ℝ}
    (hη : EdgeTruncationBandwidth η ε) :
    Tendsto (fun n : ℕ ↦ 1/((n:ℝ)*η n)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hη.remainder
  · filter_upwards [hη.eventually_pos] with n hn using by positivity
  · filter_upwards [hη.eventually_pos, eventually_ge_atTop 1] with n hn hn₁
    have h := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by exact_mod_cast hn₁)
      (show (-1:ℝ) ≤ ε-1 by linarith only [hη.exponent_pos])
    rw [Real.rpow_neg_one] at h
    rw [one_div, mul_inv_rev, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right h hn.le

/-- The O_P(1/(nηₙ)) comparison gives convergence to zero in probability under the
bandwidth assumptions of Lemma C.3. It applies in particular to the maximum of the
two restoration errors. -/
theorem EdgeTruncationBandwidth.restorationError_tendsToZero {η : ℕ → ℝ} {ε : ℝ}
    (hη : EdgeTruncationBandwidth η ε) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Z : ∀ n, Ω n → ℝ}
    (hZ : IsBoundedInProbabilityAtRate P Z (fun n ↦ 1/((n:ℝ)*η n))) :
    TendsToZeroInProbability P Z := by
  intro δ hδ
  have htail := (hZ.bandwidth (η := fun _ ↦ δ/2) (.of_forall fun _ ↦ half_pos hδ)
    (by simpa only [zero_div] using hη.inv_sampleSize_mul_tendsTo_zero.div_const (δ/2))).1
  have h := (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) _)).mp htail
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    (fun _ ↦ measure_mono (fun _ hω ↦ (half_lt_self hδ).trans_le hω))

end Papers.arxiv_2612_50207
