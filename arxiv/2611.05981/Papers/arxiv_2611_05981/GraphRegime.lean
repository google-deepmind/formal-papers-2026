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

public import Papers.arxiv_2611_05981.GraphContraction
public import Papers.arxiv_2611_05981.SquareDecay

/-!
# An explicit uniform contraction factor on the whole counting range
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter Comparison
open scoped Topology

variable {d k : ℕ} {α : ℝ}

/-- Intensity of a signed incident clause in the ordinary Poisson tree. -/
@[expose] def intensity (d : ℕ) (α : ℝ) := ((d : ℝ) + 1) * α / 2 ^ (d + 1)

/-- Uniform lower variance used for the pinned marginal estimate. -/
@[expose] def reserve (k : ℕ) := 1 / (64 * log k ^ 2)

/-- The contraction factor in Lemma 6.9. -/
@[expose] def kappa (k : ℕ) := exp (-(k / (256 * log k ^ 2)))

theorem intensity_eq (d : ℕ) (α : ℝ) : (d + 1) * α = rate d (intensity d α) := by
  rw [rate, intensity, mul_div_cancel₀ _ (by positivity)]

theorem reserve_mem (hl : 1 ≤ log k) : reserve k ∈ Set.Icc (0 : ℝ) (1 / 6) := by
  have hp := zero_lt_one.trans_le hl
  unfold reserve
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [one_le_pow₀ hl (n := 2)]

theorem kappa_lt (hk : 1 < k) : kappa k < 1 := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have hl := log_pos hk'
  rw [kappa, exp_lt_one_iff, neg_lt_zero]
  positivity

theorem kappa_bound (h : Ordinary.Window d ((d + 1) * α))
    (hk : 128 ≤ k) (hd : d = k - 1) (hl : 1 ≤ log k) (hL : intensity d α ≤ k)
    (hv : 16 * log k ≤ k * reserve k) :
    8 * meanCoeff d (reserve k) ((d + 1) * α) ≤ kappa k := by
  have hc := Square.mean_fast h hd hk (reserve_mem hl) hv (intensity_eq d α) hL
  refine (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 8)).trans ?_
  have hx : log 8 ≤ k * reserve k / 4 := by
    have he := log_le_log (by norm_num : (0 : ℝ) < 8)
      (show (8 : ℝ) ≤ k by exact_mod_cast (show 8 ≤ k by omega))
    linarith only [hv, hl, he]
  rw [← exp_log (by norm_num : (0 : ℝ) < 8), ← exp_add, kappa, exp_le_exp]
  rw [show (k : ℝ) / (256 * log k ^ 2) = k * reserve k / 4 by unfold reserve; ring]
  linarith only [hx]

/-- Common hypotheses for the finite graph to tree comparison. -/
structure Regime (d : ℕ) (α : ℝ) : Prop where
  nonneg : 0 ≤ α
  width : 1 < d + 1
  log_bound : 1 ≤ log (d + 1)
  window : Ordinary.Window d ((d + 1) * α)
  many : Enough d α (log (d + 1))
  charge : 8 * meanCoeff d (reserve (d + 1)) ((d + 1) * α) ≤ kappa (d + 1)

theorem regime_eventual :
    ∀ᶠ d : ℕ in atTop, ∀ α : ℝ, 0 ≤ α → α ≤ countDensity (d + 1) → Regime d α := by
  have hs : Tendsto (fun d : ℕ ↦ d + 1) atTop atTop := tendsto_add_atTop_nat 1
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hs
  have hr := (isLittleO_pow_log_id_atTop (n := 3)).tendsto_div_nhds_zero.comp ht
  filter_upwards [eventually_ge_atTop 128, enough_eventual, eventual_window,
    (tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    hr.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 1024)] with d hd he hw hl hr α ha hu
  let k := d + 1
  have hk : 128 ≤ k := by omega
  have hk' : 0 < (k : ℝ) := by unfold k; positivity
  change log k ^ 3 / k ≤ (1 : ℝ) / 1024 at hr
  change 1 ≤ log k at hl
  have hl' := zero_lt_one.trans_le hl
  have hv : 16 * log k ≤ k * reserve k := by
    rw [reserve, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hk').mp hr]
  have hu' : α ≤ 2 ^ k := by
    refine hu.trans ?_
    rw [countDensity, ite_eq_left (show 2 ≤ d + 1 by omega)]
    apply mul_le_of_le_one_right (by positivity)
    change log 2 - 1 / log k ≤ 1
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), one_div_pos.mpr hl']
  have hD := mul_le_mul_of_nonneg_left hu' (by positivity : (0 : ℝ) ≤ d + 1)
  have hw' := hw _ (mul_nonneg (by positivity) ha) hD
  have hL : intensity d α ≤ k := by
    rw [intensity, div_le_iff₀ (by positivity), show k = d + 1 from rfl, Nat.cast_succ]
    exact hD
  have hb : 1 ≤ log (d + 1) := by simpa only [k, Nat.cast_succ] using hl
  exact ⟨ha, by omega, hb, hw', he _ hu, kappa_bound hw' hk rfl hl hL hv⟩

theorem Regime.dpos (h : Regime d α) : 0 < d := by have := h.width; omega

theorem Regime.succ (h : Regime d α) (t : ℕ) :
    asymptotic d (t + 1) α ≤ kappa (d + 1) * asymptotic d t α := by
  have hl : 1 ≤ log (↑(d + 1 : ℕ)) := by rw [Nat.cast_succ]; exact h.log_bound
  have hv : reserve (d + 1) ≤ 1 / (64 * log (d + 1) ^ 2) := by
    rw [reserve, Nat.cast_succ]
  exact (asymptotic_succ h.nonneg h.window (zero_lt_one.trans_le h.log_bound)
    h.many (reserve_mem hl) hv t).trans (mul_le_mul_of_nonneg_right h.charge
      (asymptotic_mem h.dpos h.nonneg t).1)

theorem Regime.geometric (h : Regime d α) (t : ℕ) :
    asymptotic d t α ≤ 2 * kappa (d + 1) ^ t := by
  induction t with
  | zero => simpa only [pow_zero, mul_one] using (asymptotic_mem h.dpos h.nonneg 0).2
  | succ t ih =>
    exact (h.succ t).trans ((mul_le_mul_of_nonneg_left ih
      (show 0 ≤ kappa (d + 1) from (exp_pos _).le)).trans_eq
        (by rw [pow_succ]; ring))

theorem Regime.vanish (h : Regime d α) :
    Tendsto (fun t ↦ asymptotic d t α) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ kappa (d + 1) from (exp_pos _).le) (kappa_lt h.width)).const_mul 2
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun t ↦ (asymptotic_mem h.dpos h.nonneg t).1) h.geometric

end

end

end Papers.arxiv_2611_05981.GraphLaw
