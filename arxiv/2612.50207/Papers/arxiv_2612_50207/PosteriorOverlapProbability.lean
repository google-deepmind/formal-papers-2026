/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Papers.arxiv_2612_50207.Tuning
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Passing posterior moment bounds to convergence in probability -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set
open scoped Topology

/-- On a spectral event of probability tending to one, a vanishing trace error, a
vanishing radial error and a deterministic term of order (1/n) control the moment. -/
theorem posteriorMoment_tendsToZero_of_trace_bound {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) (M T Z κ : ∀ n, Ω n → ℝ)
    {s a b : ℝ} (hb : 0 < b)
    (hf : Tendsto (fun n ↦ P n {ω | κ n ω < s}) atTop (𝓝 0))
    (ht : TendsToZeroInProbability P T) (hz : TendsToZeroInProbability P Z)
    (hm : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, s ≤ κ n ω →
      |M n ω| ≤ T n ω + a / n + b * Z n ω) :
    TendsToZeroInProbability P M := by
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  have htail := (hf.add (ht (ε / 3) he)).add (hz ((ε / 3) / b) (div_pos he hb))
  simp only [zero_add] at htail
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n : ℕ ↦ a / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (.of_forall fun _ ↦ zero_le)
  filter_upwards [hm, ha.eventually_lt_const he] with n hn hsmall
  let G := {ω | κ n ω < s}
  let U := {ω | ε / 3 ≤ |T n ω|}
  let V := {ω | (ε / 3) / b ≤ |Z n ω|}
  apply (measure_mono_ae (t := (G ∪ U) ∪ V) ?_).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  filter_upwards [hn] with ω hbound hbad
  by_contra hout
  have hg : s ≤ κ n ω := le_of_not_gt fun h ↦ hout (Or.inl (Or.inl h))
  have hu : |T n ω| < ε / 3 := lt_of_not_ge fun h ↦ hout (Or.inl (Or.inr h))
  have hv : |Z n ω| < (ε / 3) / b := lt_of_not_ge fun h ↦ hout (Or.inr h)
  have hz' : Z n ω * b < ε / 3 := (lt_div_iff₀ hb).1 ((le_abs_self _).trans_lt hv)
  change ε ≤ |M n ω| at hbad
  rw [mul_comm] at hz'
  linarith only [hbad, hbound hg, (le_abs_self _).trans_lt hu, hsmall, hz']

/-- A fixed posterior probability of error is controlled by its mean squared error. -/
theorem posterior_tail_le_squared_deviation {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (A : Θ → ℝ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hI : Integrable (fun u ↦ (A u - θ)^2) μ) :
    μ.real {u | ε ≤ |A u - θ|} ≤ (∫ u, (A u - θ)^2 ∂μ) / ε^2 := by
  have heq : {u | ε ≤ |A u - θ|} = {u | ε^2 ≤ (A u - θ)^2} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    rw [← sq_abs (A u - θ), sq_le_sq₀ hε.le (abs_nonneg _)]
  rw [heq]
  apply (le_div_iff₀ (sq_pos_of_pos hε)).2
  rw [mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun u ↦ sq_nonneg (A u - θ)) hI _

/-- For a pair the sum of the two posterior mean squared errors bounds the joint tail
in the maximum metric, after division by the squared tolerance. -/
theorem posterior_pair_tail_le_squared_deviations {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (A : Θ → ℝ × ℝ) (t : ℝ × ℝ) {ε : ℝ}
    (hε : 0 < ε) (hx : Integrable (fun u ↦ ((A u).1 - t.1)^2) μ)
    (hy : Integrable (fun u ↦ ((A u).2 - t.2)^2) μ) :
    μ.real {u | ε ≤ dist (A u) t} ≤
      ((∫ u, ((A u).1 - t.1)^2 ∂μ) + (∫ u, ((A u).2 - t.2)^2 ∂μ)) / ε^2 := by
  let S := {u | ε ≤ |(A u).1 - t.1|}
  let T := {u | ε ≤ |(A u).2 - t.2|}
  have hset : {u | ε ≤ dist (A u) t} = S ∪ T := by
    ext u
    simp only [Set.mem_ofPred_eq, Prod.dist_eq, Real.dist_eq, le_max_iff, Set.mem_union, S, T]
  rw [hset, add_div]
  exact (measureReal_union_le S T).trans (add_le_add
    (posterior_tail_le_squared_deviation μ _ t.1 hε hx)
    (posterior_tail_le_squared_deviation μ _ t.2 hε hy))

end Papers.arxiv_2612_50207
