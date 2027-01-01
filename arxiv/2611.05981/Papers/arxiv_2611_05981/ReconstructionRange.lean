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

public import Papers.arxiv_2611_05981.GraphRegime
public import Papers.arxiv_2611_05981.ConnectivityEndpoint

/-!
# Rescaling the two sides of the reconstruction transition
-/

namespace Papers.arxiv_2611_05981.Reconstruction

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw SoftField

open Filter
open scoped Topology

variable {d k : ℕ} {α u v : ℝ}

/-- Center of the transition on the scale kα / 2^k. -/
@[expose] def center (k : ℕ) := log k + log (log k) + gammaStar

/-- Density a fixed additive amount above or below the center on that scale. -/
@[expose] def line (k : ℕ) (ε : ℝ) := (2 : ℝ) ^ k / k * (center k + ε)

/-- Lower margin in the connectivity theorem. -/
@[expose] def margin (k : ℕ) := 1 / log (log k) ^ (1 / 16 : ℝ)

theorem endpoint_eq (hk : 3 ≤ k) : Connectivity.endpoint k = line k (-margin k) := by
  rw [Connectivity.endpoint, connectivityDensity, ite_eq_left hk, line, center, margin,
    sub_eq_add_neg]

theorem line_mono (k : ℕ) : Monotone (line k) :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_left (add_le_add_right h _) (by positivity)

theorem line_iff (hk : 0 < k) : line k u ≤ α ↔ center k + u ≤ (k : ℝ) * α / 2 ^ k := by
  have hp : 0 < (k : ℝ) := by positivity
  rw [line, div_mul_eq_mul_div, div_le_iff₀ hp, le_div_iff₀ (by positivity),
    mul_comm α, mul_comm (center k + u)]

theorem le_line (hk : 0 < k) : α ≤ line k u ↔ (k : ℝ) * α / 2 ^ k ≤ center k + u := by
  have hp : 0 < (k : ℝ) := by positivity
  rw [line, div_mul_eq_mul_div, le_div_iff₀ hp, div_le_iff₀ (by positivity),
    mul_comm α, mul_comm (center k + u)]

theorem intensity_above (h : line (d + 1) u ≤ α) :
    center (d + 1) + u ≤ intensity d α := by
  simpa only [intensity, Nat.cast_succ] using (line_iff (Nat.succ_pos d)).mp h

theorem intensity_below (hd : 3 ≤ d + 1) (h : α ≤ Connectivity.endpoint (d + 1)) :
    intensity d α ≤ center (d + 1) - margin (d + 1) := by
  rw [endpoint_eq hd] at h
  simpa only [intensity, Nat.cast_succ, sub_eq_add_neg] using (le_line (Nat.succ_pos d)).mp h

theorem intensity_upper (h : Regime d α) (hu : α ≤ countDensity (d + 1)) :
    intensity d α ≤ ((d + 1 : ℕ) : ℝ) := by
  have hα : α ≤ 2 ^ (d + 1) := by
    refine hu.trans ?_
    rw [countDensity, ite_eq_left (show 2 ≤ d + 1 from h.width)]
    apply mul_le_of_le_one_right (by positivity)
    rw [Nat.cast_succ]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      one_div_pos.mpr (zero_lt_one.trans_le h.log_bound)]
  rw [intensity, Nat.cast_succ, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hα (by positivity)

theorem line_range (u : ℝ) :
    ∀ᶠ k : ℕ in atTop, 0 ≤ line k u ∧ line k u ≤ countDensity k := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := tendsto_log_atTop.comp ht
  have hs := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  filter_upwards [eventually_ge_atTop 3, hl.eventually_ge_atTop 8, hl.eventually_ge_atTop |u|,
    hs.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 12)] with k hk hL hu hs
  change 8 ≤ log k at hL
  change |u| ≤ log k at hu
  change log k / k ≤ (1 : ℝ) / 12 at hs
  have hp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hl' : 0 < log k := by linarith
  have hb : 0 ≤ center k + u := by
    unfold center
    linarith only [gammaStar_bounds.1, (abs_le.mp hu).1, log_nonneg (by linarith : 1 ≤ log k)]
  refine ⟨mul_nonneg (by positivity) hb, ?_⟩
  rw [countDensity, ite_eq_left (show 2 ≤ k by omega), line, div_mul_eq_mul_div,
    mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi : 1 / log k ≤ (1 : ℝ) / 8 := one_div_le_one_div_of_le (by norm_num) hL
  have h₁ : (center k + u) / k ≤ (1 : ℝ) / 4 := by
    apply (div_le_iff₀ hp).mpr
    unfold center
    linarith only [log_le_sub_one_of_pos hl', gammaStar_bounds.2, (abs_le.mp hu).2,
      (div_le_iff₀ hp).mp hs]
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, log_inv] at h₂
  linarith only [h₁, hi, h₂]

theorem margin_zero : Tendsto margin atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))

end

end

end Papers.arxiv_2611_05981.Reconstruction
