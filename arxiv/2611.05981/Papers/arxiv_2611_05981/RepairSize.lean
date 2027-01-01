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

public import Papers.arxiv_2611_05981.ConnectivityReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repair sizes and the first large stage of Algorithm 3

The estimates of Lemma 7.12 are uniform over starting sets. Once the width
is fixed, the dimension only has to dominate the rounding error and a
single tree insertion. We retain the constants in the linear size bound.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Filter Finset Connectivity

variable {n k : ℕ} {ρ : ℝ}

/-- Quantitative hypotheses for the deterministic repair estimate. -/
structure SizeBounds (n k : ℕ) (ρ : ℝ) : Prop where
  hk : 4 ≤ k
  hl : 2 ≤ Real.log k
  hp : 0 < ρ
  hr : ρ < 1
  hn : 0 < n
  small : 1024 * Real.log k ^ 20 * ρ ≤ 1
  le_one : 1 ≤ ρ ^ 4 * n
  jump : Real.log k ^ 6 ≤ ρ * n / 2

/-- All the numerical hypotheses hold at the repair scale of Section 7. -/
theorem eventual_sizeBounds :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, SizeBounds n k (repairScale k) := by
  filter_upwards [eventually_ge_atTop 1024,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
    with k hk hl
  change 2 ≤ Real.log k at hl
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) := by positivity
  obtain ⟨hρ, _, hr⟩ := repairScale_bounds (k := k) (by omega)
  have hs : 1024 * Real.log k ^ 20 * repairScale k ≤ 1 := by
    rw [repairScale, ite_eq_left (show 2 ≤ k by omega), ← div_eq_mul_inv,
      div_le_one (by positivity)]
    have hlog : 0 < Real.log k := by linarith
    have hceil := Nat.ceil_pos.mpr (pow_pos hlog 6)
    calc
      _ ≤ (k : ℝ) * k ^ 20 := mul_le_mul hk'
        (pow_le_pow_left₀ hlog.le (by linarith [Real.log_le_sub_one_of_pos hp]) 20)
        (by positivity) hp.le
      _ = (k : ℝ) ^ 21 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (1 / repairScale k ^ 4), tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (2 * Real.log k ^ 6 / repairScale k)] with n hn hd hj
  exact ⟨by omega, hl, hρ, hr, hn, hs, (div_le_iff₀' (by positivity)).mp hd,
    by linarith only [(div_le_iff₀' hρ).mp hj]⟩

namespace SizeBounds

variable (h : SizeBounds n k ρ) {U V R W J N A B F T : ℝ}

include h

theorem log_one : 1 ≤ Real.log k := (by norm_num : (1 : ℝ) ≤ 2).trans h.hl

theorem hl6 : 1 ≤ Real.log k ^ 6 := one_le_pow₀ h.log_one

private theorem scale : 1024 * ρ ≤ 1 := by
  have hl := one_le_pow₀ h.log_one (n := 20)
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hl]) h.hp.le) h.small

private theorem d_le : ρ ^ 4 * n ≤ ρ * n / 1024 := by
  have hs := mul_le_mul_of_nonneg_right h.scale
    (show (0 : ℝ) ≤ ρ * n by have := h.hp; positivity)
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h.hp.le h.hr.le
    (by decide : 2 ≤ 4)) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  linarith only [hs, ht]

/-- The initial set is strictly below the size barrier. -/
theorem base (hw : 2 * W ≤ ρ ^ 2 * n) : W < ρ * n / 4 := by
  have hp := mul_pos h.hp (Nat.cast_pos.mpr h.hn)
  linarith only [hp, hw, mul_le_mul_of_nonneg_right h.scale hp.le]

/-- Either branch grows the repair set by at most half the permitted scale. -/
theorem step (hu : U < ρ * n / 4) (hv : V ≤ U + max (Real.log k ^ 6) 2) :
    V ≤ ρ * n := by
  have he := pow_le_pow_left₀ (by norm_num) h.hl 6
  rw [max_eq_left (by linarith only [he])] at hv
  linarith only [hu, hv, h.jump, he]

/-- The matching bound required to apply Hall just before augmentation. -/
theorem augment (hu : U ≤ ρ * n) (hj : J ≤ ρ ^ 4 * n + N)
    (hn : N < max (ρ ^ 4 * n) (U / (1024 * Real.log k ^ 20))) : 2 * J < ρ * n := by
  have hp := mul_pos h.hp (Nat.cast_pos.mpr h.hn)
  have hl := one_le_pow₀ h.log_one (n := 20)
  have hd : U / (1024 * Real.log k ^ 20) ≤ ρ * n / 1024 := by
    apply (div_le_iff₀ (by linarith only [hl] : 0 < 1024 * Real.log k ^ 20)).mpr
    linarith only [hu, mul_le_mul_of_nonneg_right hl hp.le]
  linarith only [hj, hp, h.d_le, hn.trans_le (max_le h.d_le hd)]

/-- Pad a set to the lower endpoint of the forcing-clause estimate. -/
theorem enlarge (R : Finset (Fin n)) (hr : (R.card : ℝ) ≤ ρ * n) :
    ∃ S : Finset (Fin n), R ⊆ S ∧ ρ ^ 4 * n ≤ (S.card : ℝ) ∧ S.card ≤ ⌈2 * ρ * n⌉₊ ∧
      (S.card : ℝ) ≤ R.card + (↑⌈ρ ^ 4 * n⌉₊ : ℝ) := by
  have hn : ρ * n ≤ (n : ℝ) := mul_le_of_le_one_left (by positivity) h.hr.le
  have hp := mul_pos h.hp (Nat.cast_pos.mpr h.hn)
  have hmax : max R.card ⌈ρ ^ 4 * n⌉₊ ≤ n := by
    refine max_le (Nat.cast_le.mp (hr.trans hn)) (Nat.ceil_le.mpr ?_)
    linarith only [hn, hp, h.d_le]
  obtain ⟨S, hR, _, hc⟩ := exists_subsuperset_card_eq (subset_univ R)
    (le_max_left R.card ⌈ρ ^ 4 * n⌉₊) (by simpa using hmax)
  refine ⟨S, hR, ?_, ?_, ?_⟩
  · rw [hc]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  · rw [hc]
    refine max_le (Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _))) (Nat.ceil_le_ceil ?_)
    · linarith only [hr, hp]
    · linarith only [hp, h.d_le]
  · rw [hc, Nat.cast_max]
    exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))

/-- The weighted link count `B` controls the number `A` of multi-true
assigned clauses, also when the set is too small for the link bound. -/
theorem multi (hr : 0 ≤ R) (hu : 0 ≤ U) (ha : A ≤ U) (hl : U - R + A - ρ ^ 4 * n ≤ B)
    (hb : ρ ^ 4 * n ≤ U → B < (1 + 1 / (4 * Real.log k ^ 6)) * U) :
    A ≤ R + (↑⌈ρ ^ 4 * n⌉₊ : ℝ) + U / (4 * Real.log k ^ 6) := by
  have hd := Nat.le_ceil (ρ ^ 4 * n)
  rcases le_total (ρ ^ 4 * n) U with he | he
  · have h' := hb he
    rw [add_mul, one_mul, one_div, inv_mul_eq_div] at h'
    linarith only [h', hd, hl]
  · have hs : 0 ≤ U / (4 * Real.log k ^ 6) :=
      div_nonneg hu (by linarith only [h.hl6])
    linarith only [ha, he, hd, hr, hs]

/-- The number of retained trees is bounded by adding the possible forcing,
multi-true and exceptional associations. Each contributes at most `(ln k)^6`
variables. -/
theorem tree_bound (hr0 : 0 ≤ R) (ht : U ≤ R + Real.log k ^ 6 * T)
    (ht' : T ≤ F + A + ρ ^ 4 * n)
    (hf : F ≤ Real.log k ^ 8 * (R + (↑⌈ρ ^ 4 * n⌉₊ : ℝ)))
    (ha : A ≤ R + (↑⌈ρ ^ 4 * n⌉₊ : ℝ) + U / (4 * Real.log k ^ 6)) :
    U ≤ 2 * Real.log k ^ 14 * (R + (↑⌈ρ ^ 4 * n⌉₊ : ℝ)) := by
  let l := Real.log k
  let r := R + (↑⌈ρ ^ 4 * n⌉₊ : ℝ)
  have hl : 2 ≤ l := h.hl
  have hl6 : 1 ≤ l ^ 6 := h.hl6
  have hh : 6 ≤ l ^ 8 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hl 8]
  have hr : R ≤ r := le_add_of_nonneg_right (by positivity)
  have hr' := hr0.trans hr
  have hd : ρ ^ 4 * n ≤ r :=
    (Nat.le_ceil _).trans (le_add_of_nonneg_left hr0)
  have htree : T ≤ l ^ 8 * r + 2 * r + U / (4 * l ^ 6) := by
    change F ≤ l ^ 8 * r at hf
    change A ≤ r + U / (4 * l ^ 6) at ha
    linarith only [ht', hf, ha, hd]
  have he : l ^ 6 * (U / (4 * l ^ 6)) = U / 4 := by
    have hp : 0 < l := by linarith
    field_simp
  have hc := mul_le_mul_of_nonneg_left htree (show 0 ≤ l ^ 6 by positivity)
  have ha' := mul_le_mul_of_nonneg_right hh (show 0 ≤ l ^ 6 * r by positivity)
  have hr6 := mul_le_mul_of_nonneg_right hl6 hr'
  change U ≤ R + l ^ 6 * T at ht
  change U ≤ 2 * l ^ 14 * r
  linarith only [hc, ha', he, hr6, hr, ht]

/-- The linear repair bound after controlling the pair matching. -/
theorem linear (hw0 : 0 ≤ W) (hu0 : 0 ≤ U)
    (ht : U ≤ 2 * Real.log k ^ 14 * (R + (↑⌈ρ ^ 4 * n⌉₊ : ℝ)))
    (hr : R ≤ W + 4 * Real.log k ^ 6 * J) (hj : J ≤ ρ ^ 4 * n + N)
    (hn : N < max (ρ ^ 4 * n) (U / (1024 * Real.log k ^ 20))) :
    U ≤ 4 * Real.log k ^ 14 * W + 32 * Real.log k ^ 20 * (ρ ^ 4 * n) := by
  let l := Real.log k
  let d := ρ ^ 4 * n
  have hl : 1 ≤ l := h.log_one
  have hp : 0 < l := zero_lt_one.trans_le hl
  have hd : 1 ≤ d := h.le_one
  have hd' := zero_lt_one.trans_le hd
  have hc : (↑⌈d⌉₊ : ℝ) ≤ 2 * d := by
    linarith only [Nat.ceil_lt_add_one hd'.le, hd]
  have hs : N ≤ d + U / (1024 * l ^ 20) :=
    hn.le.trans (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left hd'.le))
  have hj' : J ≤ 2 * d + U / (1024 * l ^ 20) := by
    change J ≤ d + N at hj
    linarith only [hs, hj]
  have he : l ^ 20 * (U / (1024 * l ^ 20)) = U / 1024 := by field_simp
  have hJ := mul_le_mul_of_nonneg_left hj' (show 0 ≤ l ^ 20 by positivity)
  have hc' := mul_le_mul_of_nonneg_left hc (show 0 ≤ l ^ 14 by positivity)
  have hd20 := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hl (by decide : 14 ≤ 20)) hd'.le
  change U ≤ 2 * l ^ 14 * (R + (↑⌈d⌉₊ : ℝ)) at ht
  change R ≤ W + 4 * l ^ 6 * J at hr
  have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ l ^ 14 by positivity)
  change U ≤ 4 * l ^ 14 * W + 32 * l ^ 20 * d
  linarith only [ht, hJ, he, hc', hd20, hr',
    show 0 ≤ l ^ 14 * W by positivity, show 0 ≤ l ^ 20 * d by positivity]

/-- The linear bound is below the size barrier and satisfies the size
condition for good repairs. -/
theorem below (hw0 : 0 ≤ W) (hw : 2 * W ≤ ρ ^ 2 * n)
    (hu : U ≤ 4 * Real.log k ^ 14 * W + 32 * Real.log k ^ 20 * (ρ ^ 4 * n)) :
    8 * ρ * U ≤ 4 * W + ρ ^ 3 * n ∧ U < ρ * n / 4 := by
  have hp := h.hp
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr h.hn
  have hr := mul_pos hp hn
  have hs : 1024 * Real.log k ^ 14 * ρ ≤ 1 := by
    have hl := pow_le_pow_right₀ h.log_one (by decide : 14 ≤ 20)
    linarith only [h.small, mul_le_mul_of_nonneg_right hl hp.le]
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hs hw0
    have h2 := mul_le_mul_of_nonneg_right h.small (show 0 ≤ ρ ^ 4 * n by positivity)
    have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le h.hr.le
      (by decide : 3 ≤ 4)) hn.le
    linarith only [mul_le_mul_of_nonneg_left hu hp.le, h1, h2, h3, hw0,
      show 0 ≤ ρ ^ 3 * n by positivity]
  · have h1 := mul_le_mul_of_nonneg_left hw (show 0 ≤ Real.log k ^ 14 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hs hr.le
    have h3 := mul_le_mul_of_nonneg_right h.small (show 0 ≤ ρ ^ 3 * n by positivity)
    have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le h.hr.le
      (by decide : 1 ≤ 3)) hn.le
    linarith only [hu, h1, h2, h3, h4, hr]

/-- Combining the retained-tree, non-tree and no-tree estimates of Lemma 7.12. -/
theorem finish (hw0 : 0 ≤ W) (hr0 : 0 ≤ R) (hu0 : 0 ≤ U) (hw : 2 * W ≤ ρ ^ 2 * n)
    (ht : U ≤ R + Real.log k ^ 6 * T) (ht' : T ≤ F + A + ρ ^ 4 * n)
    (hf : F ≤ Real.log k ^ 8 * (R + (↑⌈ρ ^ 4 * n⌉₊ : ℝ)))
    (ha : A ≤ R + (↑⌈ρ ^ 4 * n⌉₊ : ℝ) + U / (4 * Real.log k ^ 6))
    (hr : R ≤ W + 4 * Real.log k ^ 6 * J) (hj : J ≤ ρ ^ 4 * n + N)
    (hn : N < max (ρ ^ 4 * n) (U / (1024 * Real.log k ^ 20))) :
    8 * ρ * U ≤ 4 * W + ρ ^ 3 * n ∧ U < ρ * n / 4 :=
  h.below hw0 hw (h.linear hw0 hu0 (h.tree_bound hr0 ht ht' hf ha) hr hj hn)

end SizeBounds

end

end Papers.arxiv_2611_05981.LocalRepair
