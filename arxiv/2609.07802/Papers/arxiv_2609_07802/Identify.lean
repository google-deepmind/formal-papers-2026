/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.Elementary
public import Papers.arxiv_2609_07802.Decrement
public import Papers.arxiv_2609_07802.TailSums
import Papers.arxiv_2609_07802.AllOrders
import Papers.arxiv_2609_07802.QBounds
import Papers.arxiv_2609_07802.Asymptotics

/-!
# Identification of `lim E_n = C₀` and the proof of Theorem 1

Since `E_n` is strictly decreasing, comparing `α_ℂ(d) − 8/(3π) = Σ_{k≥d} Δ_k` with the tail
asymptotics of `TailSums` against the second-order asymptotics `alpha_second_order` forces
`E_n > C₀` for every `n ≥ 1` and `E_n → C₀`. Theorem 1 then follows as in Section 4.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open Real Finset Filter Topology

theorem Delta_eq_wt (k : ℕ) (hk : 1 ≤ k) : Delta k = wt (Eseq k) k / (8 * π) := by
  rw [Delta_eq_Eseq k hk, wt_def]
  have hpi := Real.pi_pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : (0 : ℝ) < (k : ℝ) ^ ((3 : ℝ) / 2) * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) := by positivity
  field_simp

theorem wt_mono {c c' : ℝ} (h : c ≤ c') (k : ℕ) : wt c k ≤ wt c' k := by
  rw [wt_def, wt_def]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem wt_pos {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) : 0 < wt c k := by
  rw [wt_def]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := Real.log_nonneg hk'
  have hk0 : (0 : ℝ) < k := by linarith
  positivity

/-- Telescoping: `α_d − α_{d+M} = Σ_{j<M} Δ_{d+j}`. -/
theorem alphaC_sub_eq_sum (d M : ℕ) :
    alphaC d - alphaC (d + M) = ∑ j ∈ range M, Delta (d + j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ← ih, Delta_def, show d + (M + 1) = d + M + 1 by ring]
    ring

theorem tendsto_alphaC_shift (d : ℕ) :
    Tendsto (fun M ↦ alphaC d - alphaC (d + M)) atTop (𝓝 (alphaC d - 8 / (3 * π))) := by
  refine tendsto_const_nhds.sub ?_
  have := tendsto_alphaC.comp (tendsto_add_atTop_nat d)
  refine this.congr fun M ↦ ?_
  simp [Function.comp, add_comm]

/-- If `E_k ≤ c` for all `k ≥ d ≥ 1`, then `α_d − 8/(3π) ≤ τ_c(d)/(8π)`. -/
theorem alphaC_sub_le_of_Eseq_le {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (h : ∀ k, d ≤ k → Eseq k ≤ c) :
    alphaC d - 8 / (3 * π) ≤ tailWt c d / (8 * π) := by
  have hpi := Real.pi_pos
  have hS := ((hasSum_wt_shift c d).div_const (8 * π)).tendsto_sum_nat
  refine le_of_tendsto_of_tendsto' (tendsto_alphaC_shift d) hS fun M ↦ ?_
  rw [alphaC_sub_eq_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [Delta_eq_wt (d + j) (by omega)]
  exact div_le_div_of_nonneg_right (wt_mono (h _ (by omega)) _) (by positivity)

/-- If `c ≤ E_k` for all `k ≥ d ≥ 1`, then `τ_c(d)/(8π) ≤ α_d − 8/(3π)`. -/
theorem le_alphaC_sub_of_le_Eseq {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (h : ∀ k, d ≤ k → c ≤ Eseq k) :
    tailWt c d / (8 * π) ≤ alphaC d - 8 / (3 * π) := by
  have hpi := Real.pi_pos
  have hS := ((hasSum_wt_shift c d).div_const (8 * π)).tendsto_sum_nat
  refine le_of_tendsto_of_tendsto' hS (tendsto_alphaC_shift d) fun M ↦ ?_
  rw [alphaC_sub_eq_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [Delta_eq_wt (d + j) (by omega)]
  exact div_le_div_of_nonneg_right (wt_mono (h _ (by omega)) _) (by positivity)

private theorem second_order' :
    Tendsto (fun d : ℕ ↦ 16 * π * (d : ℝ) ^ 2 * (alphaC d - 8 / (3 * π)) - Real.log d) atTop
      (𝓝 (C0 + 1 / 2)) := by
  have := alpha_second_order
  rwa [show Real.eulerMascheroniConstant + 6 * Real.log 2 - 17 / 6 = C0 + 1 / 2 by
    rw [C0_def]; ring] at this

private theorem scaled_tail (c : ℝ) (d : ℕ) :
    16 * π * (d : ℝ) ^ 2 * (tailWt c d / (8 * π)) - Real.log d =
      2 * (d : ℝ) ^ 2 * tailWt c d - Real.log d := by
  have hpi := Real.pi_pos
  field_simp
  ring

/-- `C₀ ≤ E_n` for every `n ≥ 1`. -/
theorem C0_le_Eseq (n : ℕ) (hn : 1 ≤ n) : C0 ≤ Eseq n := by
  by_contra hlt
  push Not at hlt
  have hle : ∀ᶠ d : ℕ in atTop,
      16 * π * (d : ℝ) ^ 2 * (alphaC d - 8 / (3 * π)) - Real.log d ≤
        2 * (d : ℝ) ^ 2 * tailWt (Eseq n) d - Real.log d := by
    filter_upwards [eventually_ge_atTop n] with d hd
    rw [← scaled_tail]
    have hpi := Real.pi_pos
    have := alphaC_sub_le_of_Eseq_le (hn.trans hd) (c := Eseq n)
      fun k hk ↦ Eseq_le_of_le hn (hd.trans hk)
    gcongr
  have := le_of_tendsto_of_tendsto second_order' (tendsto_tailWt (Eseq n)) hle
  linarith

theorem C0_lt_Eseq (n : ℕ) (hn : 1 ≤ n) : C0 < Eseq n :=
  (C0_le_Eseq (n + 1) (by omega)).trans_lt (Eseq_succ_lt n hn)

/-- `E_n → C₀`. -/
theorem tendsto_Eseq : Tendsto Eseq atTop (𝓝 C0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- some `E_N < C₀ + ε`
  have hex : ∃ N, 1 ≤ N ∧ Eseq N < C0 + ε := by
    by_contra hno
    push Not at hno
    have hge : ∀ᶠ d : ℕ in atTop,
        2 * (d : ℝ) ^ 2 * tailWt (C0 + ε) d - Real.log d ≤
          16 * π * (d : ℝ) ^ 2 * (alphaC d - 8 / (3 * π)) - Real.log d := by
      filter_upwards [eventually_ge_atTop 1] with d hd
      rw [← scaled_tail]
      have hpi := Real.pi_pos
      have := le_alphaC_sub_of_le_Eseq hd (c := C0 + ε) fun k hk ↦ hno k (hd.trans hk)
      gcongr
    have := le_of_tendsto_of_tendsto (tendsto_tailWt (C0 + ε)) second_order' hge
    linarith
  obtain ⟨N, hN1, hN⟩ := hex
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 := C0_le_Eseq n (hN1.trans hn)
  have h2 := Eseq_le_of_le hN1 hn
  constructor <;> linarith

/-- `α_ℂ(d) > 8/(3π)` for `d ≥ 1`. -/
theorem eight_div_three_pi_lt_alphaC (d : ℕ) (hd : 1 ≤ d) : 8 / (3 * π) < alphaC d := by
  have h := le_alphaC_sub_of_le_Eseq hd (c := C0) fun k hk ↦ C0_le_Eseq k (hd.trans hk)
  have hpos : 0 < tailWt C0 d := by
    have hS := sum_le_hasSum (range 1) (fun j _ ↦ (wt_pos C0_pos (by omega)).le)
      (hasSum_wt_shift C0 d)
    simp only [sum_range_one, add_zero] at hS
    exact (wt_pos C0_pos hd).trans_le hS
  have hpi := Real.pi_pos
  have : 0 < tailWt C0 d / (8 * π) := by positivity
  linarith

/-- The lower estimate for the increment: `8π q_n Y_{n+1} > 1/(n+1)`. -/
theorem incr_gt (n : ℕ) (hn : 1 ≤ n) : 1 / ((n : ℝ) + 1) < 8 * π * qd n * Y (n + 1) := by
  have hs : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hq := qd_gt n hn
  have hα := eight_div_three_pi_lt_alphaC (n + 1) (by omega)
  have hpi := Real.pi_pos
  have hP : 0 < ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) := by positivity
  have hY : 8 / (3 * π) * ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) < Y (n + 1) := by
    rw [Y_def]; push_cast; rw [mul_comm (8 / (3 * π))]; exact mul_lt_mul_of_pos_left hα hP
  have h52 : ((n : ℝ) + 1) ^ ((5 : ℝ) / 2) = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
    rw [show (5 : ℝ) / 2 = 1 + 3 / 2 by norm_num, Real.rpow_add hs, Real.rpow_one]
  calc 1 / ((n : ℝ) + 1) = 8 * π * (3 / (64 * ((n : ℝ) + 1) ^ ((5 : ℝ) / 2))) *
        (8 / (3 * π) * ((n : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
        rw [h52]; field_simp; ring
    _ < 8 * π * qd n * Y (n + 1) := by
        have hq0 : 0 < 3 / (64 * ((n : ℝ) + 1) ^ ((5 : ℝ) / 2)) := by positivity
        have : 0 < 8 / (3 * π) * ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) := by positivity
        calc 8 * π * (3 / (64 * ((n : ℝ) + 1) ^ ((5 : ℝ) / 2))) *
              (8 / (3 * π) * ((n : ℝ) + 1) ^ ((3 : ℝ) / 2))
            < 8 * π * qd n * (8 / (3 * π) * ((n : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
              gcongr
          _ < 8 * π * qd n * Y (n + 1) := by
              have : 0 < 8 * π * qd n := by have := qd_pos n hn; positivity
              exact mul_lt_mul_of_pos_left hY this

/-- `E_n − E_{n+1} < log((n+1)/n) − 1/(n+1)`. -/
theorem Eseq_sub_succ_lt (n : ℕ) (hn : 1 ≤ n) :
    Eseq n - Eseq (n + 1) < Real.log (((n : ℝ) + 1) / n) - 1 / ((n : ℝ) + 1) := by
  have h1 := Eseq_succ_sub n hn
  have h2 := incr_gt n hn
  linarith

/-- `E_n − C₀ ≤ H_n − log n − γ`. -/
theorem Eseq_sub_C0_le (n : ℕ) (hn : 1 ≤ n) :
    Eseq n - C0 ≤ (harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant := by
  -- finite version: `E_n − E_{n+M} ≤ (H_n − log n) − (H_{n+M} − log(n+M))`
  have hfin : ∀ M, Eseq n - Eseq (n + M) ≤
      ((harmonic n : ℝ) - Real.log n) - ((harmonic (n + M) : ℝ) - Real.log ((n + M : ℕ) : ℝ)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have h := Eseq_sub_succ_lt (n + M) (by omega)
      have hk : (0 : ℝ) < ((n + M : ℕ) : ℝ) := by
        have : 1 ≤ n + M := by omega
        exact_mod_cast this
      rw [show n + (M + 1) = n + M + 1 by ring]
      have hH : (harmonic (n + M + 1) : ℝ) =
          (harmonic (n + M) : ℝ) + 1 / (((n + M : ℕ) : ℝ) + 1) := by
        rw [harmonic_succ]; push_cast; ring
      have hL : Real.log ((n + M + 1 : ℕ) : ℝ) = Real.log ((n + M : ℕ) : ℝ) +
          Real.log ((((n + M : ℕ) : ℝ) + 1) / ((n + M : ℕ) : ℝ)) := by
        rw [← Real.log_mul hk.ne' (by positivity)]
        congr 1; push_cast; field_simp
      rw [hH, hL]
      linarith
  have hE : Tendsto (fun M ↦ Eseq n - Eseq (n + M)) atTop (𝓝 (Eseq n - C0)) := by
    refine tendsto_const_nhds.sub ?_
    have := tendsto_Eseq.comp (tendsto_add_atTop_nat n)
    refine this.congr fun M ↦ ?_
    simp [Function.comp, add_comm]
  have hH : Tendsto (fun M ↦ ((harmonic n : ℝ) - Real.log n) -
      ((harmonic (n + M) : ℝ) - Real.log ((n + M : ℕ) : ℝ))) atTop
      (𝓝 (((harmonic n : ℝ) - Real.log n) - Real.eulerMascheroniConstant)) := by
    refine tendsto_const_nhds.sub ?_
    have := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat n)
    refine this.congr fun M ↦ ?_
    simp [Function.comp, add_comm]
  have := le_of_tendsto_of_tendsto' hE hH hfin
  linarith

/-- `E_n − C₀ < H_n − log n − γ`. -/
theorem Eseq_sub_C0_lt (n : ℕ) (hn : 1 ≤ n) :
    Eseq n - C0 < (harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant := by
  have h1 := Eseq_sub_succ_lt n hn
  have h2 := Eseq_sub_C0_le (n + 1) (by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hH : (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + 1 / ((n : ℝ) + 1) := by
    rw [harmonic_succ]; push_cast; ring
  have hL : Real.log ((n + 1 : ℕ) : ℝ) = Real.log n + Real.log (((n : ℝ) + 1) / n) := by
    rw [← Real.log_mul hn'.ne' (by positivity)]
    congr 1; push_cast; field_simp
  rw [hH, hL] at h2
  linarith

private theorem thm1Den_pos (d : ℕ) (hd : 1 ≤ d) :
    0 < 8 * π * (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
  have hpi := Real.pi_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

/-- **Theorem 1**, positivity of the lower bound. -/
theorem theorem1_lower_pos (d : ℕ) (hd : 1 ≤ d) :
    0 < (ell d - 10 / 3) / (8 * π * (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2)) :=
  div_pos (ell_sub_ten_thirds_pos d hd) (thm1Den_pos d hd)

/-- **Theorem 1**, lower bound. -/
theorem theorem1_lower (d : ℕ) (hd : 1 ≤ d) :
    (ell d - 10 / 3) / (8 * π * (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2)) <
      Delta d := by
  rw [Delta_eq_Eseq d hd]
  apply div_lt_div_of_pos_right _ (thm1Den_pos d hd)
  rw [ell_eq_log_add]
  linarith [C0_lt_Eseq d hd]

/-- **Theorem 1**, upper bound. -/
theorem theorem1_upper (d : ℕ) (hd : 1 ≤ d) :
    Delta d < ((harmonic d : ℝ) + 6 * Real.log 2 - 10 / 3) /
      (8 * π * (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
  rw [Delta_eq_Eseq d hd]
  apply div_lt_div_of_pos_right _ (thm1Den_pos d hd)
  have := Eseq_sub_C0_lt d hd
  rw [C0_def] at this
  linarith

/-- **Theorem 1** (proof). -/
theorem theorem1_proof (d : ℕ) (hd : 1 ≤ d) :
    0 < (ell d - 10 / 3) / (8 * π * (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2)) ∧
      (ell d - 10 / 3) / (8 * π * (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2)) <
        Delta d ∧
      Delta d < ((harmonic d : ℝ) + 6 * Real.log 2 - 10 / 3) /
        (8 * π * (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2)) :=
  ⟨theorem1_lower_pos d hd, theorem1_lower d hd, theorem1_upper d hd⟩

end Papers.arxiv_2609_07802
