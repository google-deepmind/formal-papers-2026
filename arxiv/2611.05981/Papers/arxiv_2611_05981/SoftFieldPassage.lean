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

public import Papers.arxiv_2611_05981.SoftFieldThreshold
import Mathlib.Tactic.Linarith

/-!
# A uniform bound on the depth before escape
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {γ δ : ℝ} {r s : ℕ}

/-- Uniform absolute constant for the number of pre-escape layers. -/
@[expose] def depthConstant := 27 + 117 / driftCap ^ 2

theorem depthConstant_ge : 27 ≤ depthConstant := le_add_of_nonneg_right (by positivity)

theorem depthConstant_pos : 0 < depthConstant :=
  lt_of_lt_of_le (by norm_num) depthConstant_ge

private theorem reciprocal_step {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (h : y ^ 2 / 9 ≤ y - x) :
    1 ≤ 9 * (1 / x - 1 / y) := by
  have hy := hx.trans_le hxy
  field_simp
  nlinarith only [h, mul_le_mul_of_nonneg_right hxy hy.le]

/-- While the log mass is positive, either its reciprocal falls at a
fixed rate or the potential itself rises at a fixed rate. -/
theorem passage_step (hγ : γ ≤ 1) (hp : 0 < H γ r - γ) :
    1 ≤ 9 * (1 / (H γ r - γ) - 1 / (H γ (r + 1) - γ)) +
      9 / driftCap ^ 2 * (H γ (r + 1) - H γ r) := by
  have hh := H_mono γ (Nat.le_succ r)
  have he := sub_le_sub hh (le_refl γ)
  rcases le_total (H γ (r + 1) - γ) driftCap with h|h
  · have hd := log_mass_drift hγ r (hp.le.trans he) h le_rfl
    have hu := reciprocal_step hp he (by linarith only [hd])
    exact hu.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hh)))
  · have hd := log_mass_drift hγ r driftCap_pos.le le_rfl h
    have ht : 1 ≤ 9 / driftCap ^ 2 * (H γ (r + 1) - H γ r) := by
      have hc := driftCap_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [hd]
    exact ht.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (one_div_le_one_div_of_le hp he))))

theorem passage_sum (hγ : γ ≤ 1) (hp : 0 < H γ r - γ) (hrs : r ≤ s) :
    (s : ℝ) - r ≤ 9 * (1 / (H γ r - γ) - 1 / (H γ s - γ)) +
      9 / driftCap ^ 2 * (H γ s - H γ r) := by
  induction s, hrs using Nat.le_induction with
  | base => simp
  | succ s hs ih =>
    have h := passage_step hγ (hp.trans_le (sub_le_sub (H_mono γ hs) le_rfl))
    rw [Nat.cast_succ]
    linarith only [h, ih]

theorem approach_half (hδ : 0 < δ) (hγ : γ ≤ gammaStar - δ)
    (hr : 8 / δ ≤ (r : ℝ)) : δ / 2 ≤ H γ r - γ := by
  have h := approach_star (show γ < gammaStar by linarith only [hδ, hγ]) r
  have he : 4 / ((r : ℝ) + 4) ≤ δ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hδ).mp hr, hδ]
  linarith only [he, hγ, h]

/-- Uniform depth control on every prefix whose potential has not yet
exceeded 13. -/
theorem depth_bound (hδ : 0 < δ) (h1 : δ ≤ 1) (hγ : γ ≤ gammaStar - δ)
    (hs : H γ s ≤ 13) : s * δ ≤ depthConstant := by
  let n := ⌈8 / δ⌉₊
  have hn : (n : ℝ) * δ ≤ 9 := by
    have he : (n : ℝ) < 8 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have ht := mul_lt_mul_of_pos_right he hδ
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at ht
    linarith only [ht, h1]
  rcases le_total s n with h|h
  · have he := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) hδ.le
    exact he.trans (hn.trans ((by norm_num : (9 : ℝ) ≤ 27).trans depthConstant_ge))
  have hp := approach_half hδ hγ (Nat.le_ceil (8 / δ))
  have hpn : 0 < H γ n - γ := lt_of_lt_of_le (by positivity) hp
  have hps : 0 < H γ s - γ := hpn.trans_le (sub_le_sub (H_mono γ h) le_rfl)
  have hpass := passage_sum (show γ ≤ 1 by linarith only [hγ, gammaStar_lt_one, hδ]) hpn h
  have hrec : 1 / (H γ n - γ) * δ ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpn]
    linarith only [hp]
  have hsum : (H γ s - H γ n) * δ ≤ 13 :=
    (mul_le_of_le_one_right (sub_nonneg.mpr (H_mono γ h)) h1).trans
      ((sub_le_self _ (H_nonneg γ n)).trans hs)
  have hc := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 9 / driftCap ^ 2)
  have hu := mul_le_mul_of_nonneg_right hpass hδ.le
  have hv : 0 ≤ 1 / (H γ s - γ) * δ := by positivity
  rw [depthConstant, show 117 / driftCap ^ 2 = 9 / driftCap ^ 2 * 13 by ring]
  linarith only [hn, hrec, hc, hu, hv]

theorem first_escape (hδ : 0 < δ) (h1 : δ ≤ 1) (hγ : γ ≤ gammaStar - δ) :
    ∃ s : ℕ, H γ s ≤ 13 ∧ 13 < H γ (s + 1) ∧ (s + 1 : ℝ) * δ ≤ depthConstant + 1 := by
  have hx : ∃ s, 13 < H γ s :=
    ((supercritical (show γ < gammaStar by linarith only [hδ, hγ])).2.eventually
      (Filter.eventually_gt_atTop 13)).exists
  have hh := Nat.find_spec hx
  have hp : 0 < Nat.find hx := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, H_zero] at hh
    norm_num at hh
  have ht := not_lt.mp (Nat.find_min hx (show Nat.find hx - 1 < Nat.find hx by omega))
  refine ⟨Nat.find hx - 1, ht, ?_, ?_⟩
  · rwa [Nat.sub_add_cancel hp]
  · linarith only [depth_bound hδ h1 hγ ht, h1]

end

end

end Papers.arxiv_2611_05981.SoftField
