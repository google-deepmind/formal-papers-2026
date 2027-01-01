/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.PolynomialRegularity
public import Papers.arxiv_2612_42617.ExponentialRegularity
public import Papers.arxiv_2612_42617.GaussianDecayRegularity
public import Papers.arxiv_2612_42617.FiniteRankConditions
public import Papers.arxiv_2612_42617.LatentComplexity
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Effective dimension and uniform trace bounds (Appendix C) -/

@[expose] public section

open Matrix Filter
open scoped Topology

namespace Papers.arxiv_2612_42617

variable {p : ℕ} {d : Fin p → ℝ}

/-- The count includes ties. Only strictly smaller eigenvalues enter the tail. -/
theorem effectiveDimension_counting_bounds (hd : ∀ i, 0 ≤ d i) {t : ℝ} (ht : 0 < t) :
    let b := (eigenvalueCountAt d t : ℝ) + (∑ i with d i < t, d i) / t
    b / 2 ≤ effectiveDimension (diagonal d) t ∧ effectiveDimension (diagonal d) t ≤ b := by
  let a := fun i => if t ≤ d i then (1 : ℝ) else d i / t
  have he : (eigenvalueCountAt d t : ℝ) + (∑ i with d i < t, d i) / t = ∑ i, a i := by
    have hc : (eigenvalueCountAt d t : ℝ) = ∑ i with t ≤ d i, (1 : ℝ) := by
      simp [eigenvalueCountAt]
    rw [hc, Finset.sum_div, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_or_gt t (d i) with hi | hi
    · simp [a, hi, not_lt.mpr hi]
    · simp [a, hi, not_le.mpr hi]
  have hterm (i : Fin p) : a i / 2 ≤ d i / (d i + t) ∧ d i / (d i + t) ≤ a i := by
    have hi := hd i
    have hp := add_pos_of_nonneg_of_pos hi ht
    dsimp [a]
    split
    · constructor
      · rw [div_le_div_iff₀ (by norm_num) hp]; linarith
      · exact (div_le_one hp).mpr (by linarith)
    · rw [div_div]
      constructor
      · exact div_le_div_of_nonneg_left hi hp (by linarith)
      · exact div_le_div_of_nonneg_left hi ht (by linarith)
  dsimp only
  rw [he, effectiveDimension_eq_trace_whitened (posSemidef_diagonal_iff.mpr hd) ht,
      trace_whitenedPopulation_diagonal d hd ht, Finset.sum_div]
  exact ⟨Finset.sum_le_sum fun i _ => (hterm i).1, Finset.sum_le_sum fun i _ => (hterm i).2⟩

/-- The weak direction formulation of effective dimension regularity in Section 4. -/
theorem effectiveDimensionBound_iff_tail {dim : ℕ → ℕ}
    {S : (n : ℕ) → Set (Fin (dim n) → ℝ)}
    (hd : ∀ n, ∀ d ∈ S n, ∀ i, 0 ≤ d i) (t₁ : ℝ) :
    (∃ C : ℝ, 0 < C ∧ ∀ n, HasEffectiveDimensionBound (S n) C t₁) ↔
      ∃ K : ℝ, 0 < K ∧ ∀ n, ∀ d ∈ S n, ∀ t : ℝ, 0 < t → t ≤ t₁ →
        (∑ i with d i < t, d i) ≤ K * t * eigenvalueCountAt d t := by
  constructor
  · rintro ⟨C, hC, hc⟩
    refine ⟨2*C, by positivity, ?_⟩
    intro n d hm t ht ht₁
    have he := (effectiveDimension_counting_bounds (hd n d hm) ht).1.trans (hc n d hm t ht ht₁)
    have hn : 0 ≤ (eigenvalueCountAt d t : ℝ) := by positivity
    rw [mul_right_comm, ← div_le_iff₀ ht]
    linarith
  · rintro ⟨K, hK, hk⟩
    refine ⟨1+K, by positivity, ?_⟩
    intro n d hm t ht ht₁
    have he := hk n d hm t ht ht₁
    rw [mul_right_comm, ← div_le_iff₀ ht] at he
    exact (effectiveDimension_counting_bounds (hd n d hm) ht).2.trans (by linarith)

/-- Appendix C's explicit polynomial constant.
Splitting the envelope at its guaranteed head size also works with unsorted entries. -/
theorem polynomial_effectiveDimension_explicit {a L U t : ℝ}
    (ha : 1 < a) (ht : 0 < t) (htL : t ≤ L) (hU : 0 ≤ U)
    (hs : HasPolynomialSpectrum d a L U) :
    effectiveDimension (diagonal d) t ≤
      (1 + 2^a * U / ((a-1)*L)) * eigenvalueCountAt d t := by
  have hL := ht.trans_le htL
  have ha₀ := zero_lt_one.trans ha
  have hgap := sub_pos.mpr ha
  let z := (L/t)^a⁻¹
  let m := ⌊z⌋₊
  have hz : 1 ≤ z := Real.one_le_rpow ((one_le_div ht).mpr htL) (inv_nonneg.mpr ha₀.le)
  have hm : 1 ≤ m := Nat.le_floor (by simpa using hz)
  have hmr : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hmr
  have hcount : min p m ≤ eigenvalueCountAt d t := polynomial_count_floor_lower hs ha₀ hL.le ht
  let K := 1 + 2^a * U / ((a-1)*L)
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hd (i) : 0 ≤ d i := le_trans (by positivity) (hs i).1
  rw [effectiveDimension_eq_trace_whitened (posSemidef_diagonal_iff.mpr hd) ht,
    trace_whitenedPopulation_diagonal d hd ht]
  let w (j : ℕ) := min 1 (U/t * ((j+1 : ℕ) : ℝ)^(-a))
  have hhead (k : ℕ) : ∑ i ∈ Finset.range k, w i ≤ (k:ℝ) := by
    simpa [w] using Finset.sum_le_sum (s := Finset.range k) (fun i _ => min_le_left 1
      (U/t * ((i+1 : ℕ) : ℝ)^(-a)))
  have hsum : (∑ i, d i / (d i + t)) ≤ ∑ j ∈ Finset.range p, w j := by
    rw [← Fin.sum_univ_eq_sum_range w]
    refine Finset.sum_le_sum fun i _ => le_min ?_ ?_
    · exact (div_le_one (add_pos_of_nonneg_of_pos (hd i) ht)).mpr (by linarith)
    · refine (div_le_div_of_nonneg_left (hd i) ht (le_add_of_nonneg_left (hd i))).trans ?_
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hs i).2 ht.le
  refine hsum.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr hcount) (zero_le_one.trans hK)))
  rcases le_total p m with hpm | hmp
  · rw [min_eq_left hpm]
    exact (hhead p).trans (le_mul_of_one_le_left (by positivity) hK)
  rw [min_eq_right hmp, ← Finset.sum_range_add_sum_Ico w hmp]
  have htail : ∑ i ∈ Finset.Ico m p, w i ≤ (U/t)*((m:ℝ)^(1-a)/(a-1)) := calc
    _ ≤ ∑ i ∈ Finset.Ico m p, (U/t)*((i+1 : ℕ):ℝ)^(-a) :=
      Finset.sum_le_sum fun _ _ => min_le_right ..
    _ = (U/t) * ∑ i ∈ Finset.Ico m p, ((i+1 : ℕ):ℝ)^(-a) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (polynomial_tail_sum ha hm hmp) (by positivity)
  have hscale : U / t ≤ U / L * (2^a * (m:ℝ)^a) := by
    have hzm : z ≤ 2 * (m:ℝ) := by linarith [show z < (m:ℝ) + 1 from Nat.lt_floor_add_one z]
    calc
      _ = U / L * z^a := by
        rw [show z^a = L/t from Real.rpow_inv_rpow (by positivity) ha₀.ne']
        field_simp
      _ ≤ U / L * (2 * (m:ℝ))^a := by gcongr
      _ = _ := by rw [Real.mul_rpow (by norm_num) hm₀.le]
  have hpow : (m:ℝ)^a*(m:ℝ)^(1-a) = m := by
    rw [← Real.rpow_add hm₀, show a+(1-a)=1 by ring, Real.rpow_one]
  refine (add_le_add (hhead m) (htail.trans
    (mul_le_mul_of_nonneg_right hscale (by positivity)))).trans (le_of_eq ?_)
  rw [show U / L * (2^a * (m:ℝ)^a) * ((m:ℝ)^(1-a)/(a-1)) =
      2^a * U / ((a-1)*L) * ((m:ℝ)^a*(m:ℝ)^(1-a)) by
        rw [div_eq_mul_inv (2^a * U), mul_inv]
        ring, hpow]
  ring

variable {dim : ℕ → ℕ} {S : (n : ℕ) → Set (Fin (dim n) → ℝ)}

/-- Both trace normalizations follow from the same bound, without an aspect ratio.
The first conclusion uses the paper's dimension and the second the sample size. -/
theorem trace_limits_of_uniform_bound (hp : Tendsto dim atTop atTop) {B : ℝ}
    (hb : ∀ n, ∀ d ∈ S n, ∑ i, d i ≤ B) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d ∈ S n, (∑ i, d i) / (dim n : ℝ) ≤ ε) ∧
      HasVanishingTrace S := by
  have hlim : Tendsto (fun n : ℕ => B / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  constructor
  · intro ε hε
    filter_upwards [((hlim.comp hp).eventually (gt_mem_nhds hε))] with n hn
    intro d hd
    exact (div_le_div_of_nonneg_right (hb n d hd) (by positivity)).trans hn.le
  · intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
    intro d hd
    exact (div_le_div_of_nonneg_right (hb n d hd) (by positivity)).trans hn.le

private theorem trace_bound_of_envelope (w : ℕ → ℝ) (hw : Summable w)
    (hw₀ : ∀ j, 0 ≤ w j) (hd : ∀ i, d i ≤ w i.val) : ∑ i, d i ≤ ∑' j, w j := by
  calc
    _ ≤ ∑ i : Fin p, w i.val := Finset.sum_le_sum fun i _ => hd i
    _ = ∑ j ∈ Finset.range p, w j := Fin.sum_univ_eq_sum_range w p
    _ ≤ _ := hw.sum_le_tsum _ (fun j _ => hw₀ j)

/-- A summable polynomial envelope. -/
theorem polynomial_uniform_trace {a L U : ℝ} (ha : 1 < a) (hU : 0 ≤ U)
    (hs : ∀ n, ∀ d ∈ S n, HasPolynomialSpectrum d a L U) :
    ∃ B : ℝ, ∀ n, ∀ d ∈ S n, ∑ i, d i ≤ B := by
  let w (j : ℕ) := ((j+1 : ℕ) : ℝ)^(-a)
  have hw : Summable w := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  refine ⟨∑' j, U * w j, ?_⟩
  intro n d hd
  exact trace_bound_of_envelope _ (hw.mul_left U) (fun j => by dsimp [w]; positivity)
    (fun i => (hs n d hd i).2)

private theorem trace_bound_of_exp {η U : ℝ} (hη : 0 < η) (hU : 0 ≤ U)
    (hs : ∀ n, ∀ d ∈ S n, ∀ i, d i ≤ U * Real.exp (-η * ((i.val + 1 : ℕ) : ℝ))) :
    ∃ B : ℝ, ∀ n, ∀ d ∈ S n, ∑ i, d i ≤ B := by
  let q := Real.exp (-η)
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)
  have hw : Summable (fun j : ℕ => q ^ (j+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq.le hq')
  refine ⟨∑' j : ℕ, U * q ^ (j+1), ?_⟩
  intro n d hd
  apply trace_bound_of_envelope _ (hw.mul_left U) (fun j => by positivity)
  intro i
  simpa only [q, ← Real.exp_natCast_mul, mul_comm (-η)] using hs n d hd i

theorem exponential_uniform_trace {η L U : ℝ} (hη : 0 < η) (hU : 0 ≤ U)
    (hs : ∀ n, ∀ d ∈ S n, HasExponentialSpectrum d η L U) :
    ∃ B : ℝ, ∀ n, ∀ d ∈ S n, ∑ i, d i ≤ B :=
  trace_bound_of_exp hη hU fun n d hd i => (hs n d hd i).2

theorem gaussianDecay_uniform_trace {η L U : ℝ} (hη : 0 < η) (hU : 0 ≤ U)
    (hs : ∀ n, ∀ d ∈ S n, HasGaussianDecaySpectrum d η L U) :
    ∃ B : ℝ, ∀ n, ∀ d ∈ S n, ∑ i, d i ≤ B := by
  refine trace_bound_of_exp hη hU fun n d hd i => (hs n d hd i).2.trans ?_
  apply mul_le_mul_of_nonneg_left _ hU
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hη.le)
  have hj : 1 ≤ ((i.val+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i.val
  nlinarith

/-- Only a uniform upper bound and a rank cap are needed for the trace estimate. -/
theorem finiteRank_uniform_trace {r : ℕ} {U : ℝ} (hU : 0 ≤ U)
    (hu : ∀ n, ∀ d ∈ S n, ∀ i, d i ≤ U)
    (hr : ∀ n, ∀ d ∈ S n, (Finset.univ.filter fun i => 0 < d i).card ≤ r) :
    ∃ B : ℝ, ∀ n, ∀ d ∈ S n, ∑ i, d i ≤ B := by
  refine ⟨r * U, ?_⟩
  intro n d hd
  calc
    _ ≤ ∑ i, if 0 < d i then U else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      split
      · exact hu n d hd i
      · exact le_of_not_gt (by assumption)
    _ = ((Finset.univ.filter fun i => 0 < d i).card : ℝ) * U := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hr n d hd) hU

/-- The converse in Section 4.2. At any fixed positive threshold the count stays
bounded, whereas the effective dimension grows at least logarithmically. -/
theorem polynomial_effectiveDimension_failure {a L U t C : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hL : 0 < L) (hU : 0 < U) (ht : 0 < t) (hC : 0 ≤ C) :
    ∀ᶠ p : ℕ in atTop, ∀ d : Fin p → ℝ, HasPolynomialSpectrum d a L U →
      C * eigenvalueCountAt d t < effectiveDimension (diagonal d) t := by
  have hdim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R := ℝ))
    exact Eventually.of_forall fun n => by simp
  have hlog := (Real.tendsto_log_atTop.comp hdim).const_mul_atTop
    (show 0 < L / (U + t) by positivity)
  filter_upwards [hlog.eventually (eventually_gt_atTop (C * (U/t)^a⁻¹))] with p hp
  intro d hs
  let w (j : ℕ) := ((j+1:ℕ):ℝ)⁻¹
  have hh : Real.log ((p+1:ℕ):ℝ) ≤ ∑ j ∈ Finset.range p, w j := by
    simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, w] using
      log_add_one_le_harmonic p
  have hd (i) : 0 ≤ d i := le_trans (by positivity) (hs i).1
  rw [effectiveDimension_eq_trace_whitened (posSemidef_diagonal_iff.mpr hd) ht,
    trace_whitenedPopulation_diagonal d hd ht]
  calc
    _ ≤ C * (U/t)^a⁻¹ := mul_le_mul_of_nonneg_left
      ((polynomial_count_upper hs ha hU ht).trans (min_le_right ..)) hC
    _ < L / (U + t) * Real.log ((p+1:ℕ):ℝ) := hp
    _ ≤ L / (U + t) * ∑ j ∈ Finset.range p, w j :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = ∑ i : Fin p, L / (U + t) * w i.val := by
      rw [← Fin.sum_univ_eq_sum_range w, Finset.mul_sum]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hj : 1 ≤ ((i.val+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos i.val
      have hu : d i ≤ U := (hs i).2.trans (mul_le_of_le_one_right hU.le
        (Real.rpow_le_one_of_one_le_of_nonpos hj (neg_nonpos.mpr ha.le)))
      have hl : w i.val ≤ ((i.val+1:ℕ):ℝ)^(-a) := by
        dsimp only [w]
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hj (by linarith)
      rw [div_mul_eq_mul_div]
      exact div_le_div₀ (hd i) ((mul_le_mul_of_nonneg_left hl hL.le).trans (hs i).1)
        (add_pos_of_nonneg_of_pos (hd i) ht) (add_le_add_left hu _)

/-- Uniform decay in the index implies vanishing average trace, at any rate of decay.
The first finitely many eigenvalues use the standing uniform operator norm bound. -/
theorem trace_div_dimension_of_uniform_decay {D : ℝ}
    (hp : Tendsto dim atTop atTop)
    (hb : ∀ n, ∀ d ∈ S n, ∀ i, d i ≤ D)
    (hdecay : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∀ n, ∀ d ∈ S n, ∀ i : Fin (dim n),
      k ≤ i.val → d i ≤ δ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d ∈ S n, (∑ i, d i) / (dim n : ℝ) ≤ ε := by
  intro ε hε
  obtain ⟨k, hk⟩ := hdecay (ε/2) (by positivity)
  have hlim : Tendsto (fun n => (k : ℝ) * D / (dim n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hp)
  filter_upwards [hp.eventually (eventually_ge_atTop k), hp.eventually (eventually_gt_atTop 0),
    hlim.eventually (gt_mem_nhds (half_pos hε))] with n hn hn₀ hsmall
  intro d hm
  have hn' : 0 < (dim n : ℝ) := Nat.cast_pos.mpr hn₀
  let w (i : ℕ) := if i < k then D else ε/2
  have hbound : ∑ i, d i ≤ ∑ j ∈ Finset.range (dim n), w j := by
    rw [← Fin.sum_univ_eq_sum_range w]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only [w]
    split
    · exact hb n d hm i
    · exact hk n d hm i (by omega)
  have hs : ∑ j ∈ Finset.range (dim n), w j ≤ k * D + (dim n : ℝ) * (ε/2) := by
    rw [← Finset.sum_range_add_sum_Ico w hn]
    apply add_le_add
    · calc
        _ = ∑ _ ∈ Finset.range k, D :=
          Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
        _ ≤ _ := by simp
    · calc
        _ = ∑ _ ∈ Finset.Ico k (dim n), ε/2 :=
          Finset.sum_congr rfl fun i hi => ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1)
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) (by positivity)
  rw [div_le_iff₀ hn']
  exact (hbound.trans hs).trans (by linarith [(div_lt_iff₀ hn').mp hsmall])

end Papers.arxiv_2612_42617
