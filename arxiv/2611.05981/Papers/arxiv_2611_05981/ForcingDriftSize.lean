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

public import Papers.arxiv_2611_05981.ForcingDriftWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bound on the expected size recurrence in Lemma 3.3

The drift comparison controls all factors up to the first passage. At the
passage itself the factor is at most eight times the iterated logarithm.
For the last two levels it suffices to bound each factor by the mean.
-/

namespace Papers.arxiv_2611_05981.ForcingDrift

public section

noncomputable section

open Filter Real

variable {k : ℕ}

private theorem weight_induction (h : Large k) {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) (mean k))
    (i : ℕ) (hi : ∀ j < i, factor k * prob k μ j < 4 * log (log k)) :
    weight k μ i * delta k ^ 2 ≤
      (i + 1 : ℝ) * exp (i * (14 * delta k)) * gauge k (prob k μ i) ^ 2 := by
  have hd := h.delta_pos
  induction i with
  | zero =>
    rw [weight, Nat.cast_zero, zero_mul, Real.exp_zero, zero_add, one_mul, one_mul, one_mul]
    exact pow_le_pow_left₀ hd.le (delta_le_gauge _ _) 2
  | succ i ih =>
    have ht := ih fun j hj ↦ hi j (Nat.lt_succ_of_lt hj)
    have hp := prob_mem k hμ.1 i
    have hw := mul_le_mul_of_nonneg_left ht (rate_bounds (k := k) hμ.1 hp).1
    have hg := mul_le_mul_of_nonneg_left (h.rate_gauge hμ hp (hi i (by omega)).le)
      (show 0 ≤ (i + 1 : ℝ) * exp (i * (14 * delta k)) by positivity)
    have hf := pow_le_pow_left₀ hd.le (delta_le_gauge k (update k μ (prob k μ i))) 2
    have h1 : 1 ≤ exp (i * (14 * delta k)) * exp (14 * delta k) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp_iff.mpr (by positivity)
    rw [weight, prob, Nat.cast_succ, add_mul (i : ℝ) 1, one_mul, Real.exp_add]
    linarith only [hw, hg, hf, mul_le_mul_of_nonneg_right h1
      (sq_nonneg (gauge k (update k μ (prob k μ i))))]

private theorem weight_before (h : Large k) {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) (mean k))
    {i : ℕ} (ht : i * delta k ≤ 257)
    (hi : ∀ j ≤ i, factor k * prob k μ j < 4 * log (log k)) :
    weight k μ i ≤ 675 * exp 3600 * log k ^ 3 := by
  have hd := h.delta_pos
  have hL := h.lpos
  have he : exp (i * (14 * delta k)) ≤ exp 3600 := Real.exp_monotone (by linarith only [ht])
  have hc : (i + 1 : ℝ) ≤ 27 * log k := by
    have hh := mul_le_mul_of_nonneg_right ht hL.le
    rw [mul_assoc, h.delta_mul] at hh
    linarith only [h.hl, hh, mul_le_mul_of_nonneg_left h.hb (Nat.cast_nonneg i)]
  have hu : gauge k (prob k μ i) ≤ 5 * (delta k * log k) := by
    rw [h.delta_mul, gauge, add_comm, ← le_sub_iff_add_le]
    exact max_le (by linarith only [hi i le_rfl, h.delta_le, h.hb])
      (by linarith only [h.delta_le, h.hb])
  have hg := pow_le_pow_left₀ (hd.le.trans (delta_le_gauge _ _)) hu 2
  apply le_of_mul_le_mul_right _ (pow_pos hd 2)
  refine (weight_induction h hμ i (fun j hj ↦ hi j hj.le)).trans ?_
  refine (mul_le_mul (mul_le_mul hc he (Real.exp_pos _).le (by positivity)) hg
    (sq_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

private theorem size_unit (h : Large k) :
    1 ≤ exp 3600 * log (log k) * log k ^ 3 := by
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by norm_num))
      (by linarith only [h.hb])) (one_le_pow₀ (by linarith only [h.hl]))

private theorem weight_passage (h : Large k) {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) (mean k))
    {i : ℕ} (ht : i * delta k ≤ 257)
    (hi : ∀ j < i, factor k * prob k μ j < 4 * log (log k)) :
    weight k μ i ≤ 6000 * (exp 3600 * log (log k) * log k ^ 3) := by
  cases i with
  | zero => rw [weight]; linarith only [size_unit h]
  | succ i =>
    have hd := h.delta_pos
    have hb := h.bpos
    rw [Nat.cast_succ] at ht
    have hw := weight_before h hμ (i := i) (by linarith only [hd, ht])
      (fun j hj ↦ hi j (by omega))
    have hr : rate k μ (prob k μ i) ≤ 8 * log (log k) := by
      refine (h.rate_le hμ (prob_mem k hμ.1 i)).trans ?_
      have hs := mul_le_mul_of_nonneg_left (hi i (by omega)).le
        (show 0 ≤ 1 + delta k by positivity)
      linarith only [hs, mul_le_mul_of_nonneg_right h.delta_le hb.le, hb]
    rw [weight]
    linarith only [size_unit h,
      mul_le_mul hr hw (weight_pos k hμ.1 i).le (by positivity)]

private theorem weight_next (h : Large k) {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) (mean k))
    {i : ℕ} {B : ℝ} (hb : 1 ≤ B) (hw : weight k μ i ≤ B) :
    weight k μ (i + 1) ≤ 3 * log k * B := by
  have hL := h.lpos
  have hr := (rate_bounds (k := k) hμ.1 (prob_mem k hμ.1 i)).2.trans (hμ.2.trans h.mean_le)
  rw [weight]
  linarith only [mul_le_mul hr hw (weight_pos k hμ.1 i).le (by positivity),
    one_le_mul_of_one_le_of_one_le (show 1 ≤ log k by linarith only [h.hl]) hb]

/-- Explicit finite-depth bounds at every allowed forcing mean. -/
theorem Large.success_size (h : Large k) {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) (mean k)) :
    ∃ t : ℕ, t ≤ 26 * log k ∧ 63 / 64 ≤ prob k μ t ∧
      weight k μ t ≤ 54000 * exp 3600 * log (log k) * log k ^ 5 := by
  obtain ⟨i, hi, he, hj⟩ := h.escape hμ
  refine ⟨i + 2, ?_, h.after_escape hμ he, ?_⟩
  · rw [Nat.cast_add, Nat.cast_ofNat]
    have ht := mul_le_mul_of_nonneg_right hi h.lpos.le
    rw [mul_assoc, h.delta_mul] at ht
    linarith only [h.hl, ht, mul_le_mul_of_nonneg_left h.hb (Nat.cast_nonneg i)]
  · have hw := weight_passage h hμ hi hj
    have hb : 1 ≤ 6000 * (exp 3600 * log (log k) * log k ^ 3) := by linarith only [size_unit h]
    refine (weight_next h hμ (one_le_mul_of_one_le_of_one_le
      (show 1 ≤ 3 * log k by linarith only [h.hl]) hb) (weight_next h hμ hb hw)).trans ?_
    exact le_of_eq (by ring)

/-- The numerical part of the first-success tree argument in Lemma 3.3,
including the Markov factor for the size cutoff. -/
theorem eventual_recurrence :
    ∀ᶠ k : ℕ in atTop, ∀ μ ∈ Set.Icc (0 : ℝ) (mean k),
      ∃ t : ℕ, t ≤ 26 * log k ∧ 63 / 64 ≤ prob k μ t ∧
        weight k μ t ≤ log k ^ 6 / 64 ∧
        15 / 16 ≤ prob k μ t * (1 - weight k μ t / log k ^ 6) := by
  have ht := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_large, ht.eventually_le_const
    (show 0 < 1 / (64 * 54000 * exp 3600) by positivity)] with k h he
  intro μ hμ
  obtain ⟨t, ht, hp, hw⟩ := h.success_size hμ
  have hL := h.lpos
  change log (log k) / log k ≤ 1 / (64 * 54000 * exp 3600) at he
  field_simp at he
  have hh : weight k μ t ≤ log k ^ 6 / 64 := hw.trans (by
    linarith only [mul_le_mul_of_nonneg_right he (pow_pos hL 5).le])
  refine ⟨t, ht, hp, hh, ?_⟩
  have h1 : 63 / 64 ≤ 1 - weight k μ t / log k ^ 6 := by
    have hx : weight k μ t / log k ^ 6 ≤ 1 / 64 :=
      (div_le_iff₀ (pow_pos hL 6)).mpr (by linarith only [hh])
    linarith only [hx]
  exact le_trans (by norm_num) (mul_le_mul hp h1 (by norm_num) (prob_mem k hμ.1 t).1)

end

end

end Papers.arxiv_2611_05981.ForcingDrift
