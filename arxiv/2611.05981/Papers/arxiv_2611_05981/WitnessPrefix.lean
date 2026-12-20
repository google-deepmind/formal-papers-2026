module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.WitnessMoment
public import Papers.arxiv_2611_05981.IncidenceParameters
public import Papers.arxiv_2611_05981.ForcingDriftScale
import Mathlib.Tactic.Linarith

/-!
# Uniform control of the forcing rate after rounding the prefix length
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real

open AuxiliaryCore

variable {n k m j q r : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N u ξ T ρ : ℝ}
  {τ : ℝ}
  {t D p δ a b β ν : ℝ} {h l s : ℕ}

open Filter ForcingDrift
open scoped Topology

/-- The center of the forcing rate in Section 8. -/
@[expose] def center (k : ℕ) := log k + log (log k) + log (34 / 13)

/-- Clause rate with the prescribed rounded number of clauses. -/
@[expose] def prefixRate (k n : ℕ) := rate n k (prefixCount k n)

theorem mean_eq (hk : 2 ≤ k) (hn : k ≤ n) :
    expectedUnforced k n = n * exp (-prefixRate k n) := by
  rw [expectedUnforced, ite_eq_right (by omega : ¬ (k < 2 ∨ n = 0)), mul_comm (k : ℝ)]
  rfl

theorem large_width (hk : Large k) : 16 ≤ k := by
  have he := log_le_self hk.kpos.le
  exact_mod_cast (show (16 : ℝ) ≤ k by linarith only [he, hk.hl])

theorem center_bounds (hk : Large k) :
    log k ≤ center k ∧ center k ≤ log k + log (log k) + 2 ∧
    center k + 1 ≤ 2 * log k ∧ 2 * log k ≤ (k : ℝ) := by
  have ha := log_nonneg (show (1 : ℝ) ≤ 34 / 13 by norm_num)
  have hb := log_le_sub_one_of_pos (show (0 : ℝ) < 34 / 13 by norm_num)
  unfold center
  refine ⟨by linarith only [hk.hb, ha], by linarith only [hb],
    by linarith only [hk.hl, hk.hbl, hb], ?_⟩
  exact le_trans (by nlinarith only [hk.hl]) hk.hlk

theorem square_power (hk : 16 ≤ k) : (k : ℝ) ^ 2 ≤ 2 ^ k - 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have ha : (16 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Nat.cast_succ, pow_succ (2 : ℝ) k]
    nlinarith only [ha, ih]

theorem rate_sandwich (hk : Large k) (hn : k ≤ n) :
    center k ≤ prefixRate k n ∧ prefixRate k n ≤ center k + 1 / k := by
  have hk' := hk.kpos
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hn
  have hn' := hk'.trans_le hkn
  have hd := square_power (large_width hk)
  have hd' : 0 < (2 : ℝ) ^ k - 1 := lt_of_lt_of_le (by positivity) hd
  obtain ⟨hl, _, hb, hc⟩ := center_bounds hk
  have ht : 1 ≤ center k := by linarith only [hk.hl, hl]
  have hf : (prefixCount k n : ℝ) * k ≤ (2 : ℝ) ^ k * center k * n ∧
      2 ^ k * center k * n - k ≤ (prefixCount k n : ℝ) * k := by
    let z := (2 : ℝ) ^ k / k * center k * n
    have hm : prefixCount k n = ⌊z⌋₊ := by
      rw [prefixCount, ite_eq_right (not_lt.mpr hk.hk)]
      rfl
    have hz : z * k = 2 ^ k * center k * n := by unfold z; field_simp
    have ht' : 0 < center k := by linarith
    rw [hm, ← hz, ← sub_one_mul]
    exact ⟨mul_le_mul_of_nonneg_right (Nat.floor_le (by unfold z; positivity)) hk'.le,
      mul_le_mul_of_nonneg_right (Nat.sub_one_lt_floor _).le hk'.le⟩
  change center k ≤ prefixCount k n * (k : ℝ) / (n * ((2 : ℝ) ^ k - 1)) ∧
    prefixCount k n * (k : ℝ) / (n * ((2 : ℝ) ^ k - 1)) ≤ _
  rw [le_div_iff₀ (mul_pos hn' hd'), div_le_iff₀ (mul_pos hn' hd')]
  have he : center k ≤ ((2 : ℝ) ^ k - 1) / k :=
    (le_div_iff₀ hk').mpr (le_trans (by nlinarith only [hk', hb, hc]) hd)
  constructor
  · linarith only [hf.2, mul_le_mul_of_nonneg_right ht hn'.le, hkn]
  · have hq := mul_le_mul_of_nonneg_right he hn'.le
    rw [div_eq_mul_one_div] at hq
    linarith only [hf.1, hq]

theorem prefix_bounds (hk : Large k) (hn : k ≤ n) :
    log k ≤ prefixRate k n ∧ prefixRate k n ≤ 2 * log k ∧ prefixRate k n ≤ k := by
  obtain ⟨ha, hb⟩ := rate_sandwich hk hn
  obtain ⟨hl, _, hc, hd⟩ := center_bounds hk
  have he : 1 / (k : ℝ) ≤ 1 :=
    (div_le_one hk.kpos).mpr (by exact_mod_cast (show 1 ≤ k by have := hk.hk; omega))
  have hf : prefixRate k n ≤ 2 * log k := by linarith only [hb, hc, he]
  exact ⟨hl.trans ha, hf, hf.trans hd⟩

theorem prefix_pos (hk : Large k) (hn : k ≤ n) : 0 < prefixRate k n :=
  hk.lpos.trans_le (prefix_bounds hk hn).1

theorem prefix_small (hk : Large k) (hn : k ≤ n) :
    exp (-prefixRate k n) ≤ 1 / 40 := by
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (by linarith only [hk.hl, (prefix_bounds hk hn).1, add_one_le_exp (prefixRate k n)])

theorem prefix_floor (hk : Large k) (hn : k ≤ n) :
    1 / (8 * k * log k) ≤ exp (-prefixRate k n) := by
  have hp : 0 < (n : ℝ) := hk.kpos.trans_le (Nat.cast_le.mpr hn)
  have he := (parameters_of_width (large_width hk) hn).2
  rw [mean_eq hk.hk hn, div_eq_mul_one_div] at he
  exact le_of_mul_le_mul_left he hp

theorem rate_scale (hk : Large k) (hn : k ≤ n) :
    13 / 34 * exp (-(1 / k)) ≤ k * exp (-prefixRate k n) * prefixRate k n ∧
    k * exp (-prefixRate k n) * prefixRate k n ≤
      13 / 34 * (1 + (log (log k) / log k + 3 / log k)) := by
  have hk' := hk.kpos
  have hl := hk.lpos
  obtain ⟨ha, hb⟩ := rate_sandwich hk hn
  have hh : (k : ℝ) * exp (-center k) * log k = 13 / 34 := by
    rw [exp_neg, center, exp_add, exp_add, exp_log hk', exp_log hl,
      exp_log (by norm_num)]
    field_simp
  constructor
  · rw [← hh, mul_right_comm, mul_assoc (k : ℝ), ← exp_add]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [hb])) hk'.le)
        (prefix_bounds hk hn).1 hl.le (by positivity)
  · have hi : prefixRate k n ≤ log k * (1 + (log (log k) / log k + 3 / log k)) := by
      rw [mul_add, mul_one, mul_add, mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hl.ne']
      have he : 1 / (k : ℝ) ≤ 1 := (div_le_one hk').mpr
        (by exact_mod_cast (show 1 ≤ k by have := hk.hk; omega))
      linarith only [hb, he, (center_bounds hk).2.1]
    rw [← hh, mul_assoc _ (log k)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg ha)) hk'.le) hi (prefix_pos hk hn).le (by positivity)

theorem log_width : Tendsto (fun k : ℕ ↦ log k) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem eventual_rate_scale (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ n ≥ k,
      |k * exp (-prefixRate k n) * prefixRate k n - 13 / 34| ≤ δ := by
  have hl : Tendsto (fun k : ℕ ↦ 13 / 34 * exp (-(1 / k))) atTop (𝓝 (13 / 34)) := by
    simpa only [neg_zero, ← Real.exp_eq_exp_ℝ, exp_zero, mul_one] using
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.exp.const_mul (13 / 34))
  have hh : Tendsto (fun k : ℕ ↦ 13 / 34 *
      (1 + (log (log k) / log k + 3 / log k))) atTop (𝓝 (13 / 34)) := by
    have hc := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_width
    have hd := tendsto_const_nhds (x := (3 : ℝ)) |>.div_atTop log_width
    simpa only [Function.comp_def, id_eq, add_zero, mul_one] using
      (((hc.add hd).const_add 1).const_mul (13 / 34))
  filter_upwards [eventually_large,
    hl.eventually_const_le (show 13 / 34 - δ < 13 / 34 by linarith),
    hh.eventually_le_const (show 13 / 34 < 13 / 34 + δ by linarith)] with k hk ha hb n hn
  obtain ⟨hu, hv⟩ := rate_scale hk hn
  rw [abs_le]
  exact ⟨by linarith only [ha, hu], by linarith only [hb, hv]⟩

end

end

end Papers.arxiv_2611_05981.Witness
