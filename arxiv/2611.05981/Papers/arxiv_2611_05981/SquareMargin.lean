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

public import Papers.arxiv_2611_05981.SquarePrediction

/-!
# Absorbing the comparison error above the critical density
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField Comparison Ordinary Filter
open scoped Topology

theorem rate_decreases {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) :
    y * exp (-y) ≤ x * exp (-x) := by
  have hi : y ≤ x * exp (y - x) := by
    have hn := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h)
    linarith only [hn, mul_le_mul_of_nonneg_left (add_one_le_exp (y - x)) (zero_le_one.trans hx)]
  refine (mul_le_mul_of_nonneg_right hi (exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← exp_add, show y - x + -y = -x by ring]

theorem edge_rate {k : ℕ} {ε : ℝ} (hk : 0 < (k : ℝ)) (hl : 1 ≤ log k)
    (h₁ : 0 ≤ log (log k) + gammaStar + ε)
    (h₂ : log (log k) + gammaStar + ε ≤ ε / 2 * log k)
    {L : ℝ} (h : log k + log (log k) + gammaStar + ε ≤ L) :
    (k - 1 : ℕ) * L * exp (-L) ≤ (1 + ε / 2) * exp (-gammaStar - ε) := by
  have hp := zero_lt_one.trans_le hl
  have hb := rate_decreases (by linarith only [hl, h₁]) h
  have hy : 0 < L := by linarith only [hl, h₁, h]
  rw [mul_assoc]
  refine (mul_le_mul (Nat.cast_le.mpr (Nat.sub_le k 1)) hb (by positivity) (by positivity)).trans ?_
  rw [show -(log k + log (log k) + gammaStar + ε) =
    -gammaStar - ε - log k - log (log k) by ring, exp_sub, exp_sub, exp_log hk, exp_log hp]
  calc
    _ = (log k + log (log k) + gammaStar + ε) / log k * exp (-gammaStar - ε) := by
      field_simp
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr (by linarith)) (exp_pos _).le

theorem margin {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℝ, log k + log (log k) + gammaStar + ε ≤ L →
      L ≤ k → log k ≤ L ∧ (k - 1 : ℕ) * L * (exp (-L) + 4 * eta (k - 1)) ≤ exp (-gammaStar) := by
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := tendsto_log_atTop.comp ht
  have hv := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hw := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (show (0 : ℝ) ≤ 9 / 10 by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 2, ht.eventually_ge_atTop 1,
    hu.eventually_ge_atTop |gammaStar + ε|, hv.eventually_le_const (show 0 < ε / 4 by positivity),
    hw.eventually_le_const (show 0 < ε * exp (-gammaStar - ε) / 16 by positivity)]
    with k hk hl hb hh hw' L hL hK
  change 1 ≤ log k at hl
  change |gammaStar + ε| ≤ log (log k) at hb
  change log (log k) / log k ≤ ε / 4 at hh
  change (k : ℝ) ^ 2 * eta k ≤ _ at hw'
  have hp := zero_lt_one.trans_le hl
  have hk' : 0 < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hk
  have ha : 0 ≤ log (log k) + gammaStar + ε := by linarith only [(abs_le.mp hb).1]
  have hc : log (log k) + gammaStar + ε ≤ ε / 2 * log k := by
    linarith only [(abs_le.mp hb).2, (div_le_iff₀ hp).mp hh]
  refine ⟨by linarith only [ha, hL], ?_⟩
  have hη : eta (k - 1) ≤ 2 * eta k := by
    have hi : eta k = eta (k - 1) * (9 / 10) := by
      rw [eta, eta, ← pow_succ, Nat.sub_add_cancel (by omega)]
    linarith only [hi, eta_pos (k - 1)]
  have hd : (k - 1 : ℕ) * L ≤ (k : ℝ) ^ 2 := by
    rw [sq]
    exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le k 1)) hK (by linarith only [ha, hL, hp]) hk'.le
  have ht' := mul_le_mul hd hη (eta_pos _).le (sq_nonneg _)
  have hg := mul_le_mul_of_nonneg_right (add_one_le_exp ε) (exp_pos (-gammaStar - ε)).le
  rw [← exp_add, add_sub_cancel] at hg
  linarith only [edge_rate hk' hl ha hc hL, hg, ht', hw']

/-- Uniform version above onset, with an absolute constant in the error bound. -/
theorem tree_prediction {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℝ, log k + log (log k) + gammaStar + ε ≤ L →
      L ≤ k → ∀ᶠ K : ℕ in atTop, ∀ t r : ℕ, ∀ (hd : 0 < k - 1) (hD : 0 ≤ rate (k - 1) L),
      let X := Ordinary.boundary hd hD K t r
      X.test (fun _ b ↦ min b (1 - b)) ≤ 1 / (k * log k) ∧
      1 / 4 - 1 / (k * log k) ≤ X.test (fun a b ↦ |b - a|) := by
  have hsub : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
    tendsto_atTop.2 fun i ↦ (eventually_ge_atTop (i + 1)).mono fun _ hk ↦ by omega
  filter_upwards [eventually_ge_atTop 2, margin he, hsub.eventually eventual_precision]
    with k hk hh hp L hL hK
  obtain ⟨hl, hb⟩ := hh L hL hK
  have hk' : 1 < (k : ℝ) := by exact_mod_cast hk
  have hlog := log_pos hk'
  have hspan : L ∈ Set.Icc (0 : ℝ) (↑(k - 1 : ℕ) + 1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
    exact ⟨hlog.le.trans hl, hK⟩
  filter_upwards [hp L hspan] with K h t r hd hD X
  have hi : (k : ℝ) * log k ≤ 2 * ((k - 1 : ℕ) * L) := by
    rw [← mul_assoc]
    apply mul_le_mul _ hl hlog.le (by positivity)
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have ht : 2 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hx : X.test (fun _ b ↦ min b (1 - b)) ≤ 1 / (k * log k) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine (mul_le_mul_of_nonneg_right hi ?_).trans (h.prediction hb t r)
    exact E_nonneg fun a _ ↦ le_min (X.unit a).1 (sub_nonneg.mpr (X.unit a).2)
  exact ⟨hx, (sub_le_sub_left hx _).trans
    (prediction_gap X ((h.window.boundary_envelope hd K t r).trans (by norm_num)))⟩

end

end

end Papers.arxiv_2611_05981.Square
