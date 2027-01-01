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

public import Papers.arxiv_2611_05981.WitnessBudget

/-!
# A uniform exponential deficit in the conditional first moment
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

/-- A common tolerance for the unforced count, number of rows and rescaled
entry rate, with the two constants in the witness argument. -/
structure Calibration (ε κ T : ℝ) : Prop where
  tol : 0 < ε
  small : ε ≤ 1 / 100
  source : 0 < κ
  test : log 2 ≤ T
  slack : T * κ ≤ 1 / 200000
  tilt : 25 * exp (-T) ≤ 1 / 200000
  margin : ∀ β a ν b : ℝ,
    |β - 13 / 34| ≤ ε → |a - 6 / 7| ≤ ε → |ν - 1| ≤ ε → 0 ≤ b → b ≤ 1 →
    upper β a ν b < -1 / 25000

theorem calibration : ∃ ε κ T : ℝ, Calibration ε κ T := by
  obtain ⟨ε, he, he', hm⟩ := uniform_margin
  let T := log 5000000
  have ht : 0 < T := log_pos (by norm_num)
  refine ⟨ε, 1 / (200000 * T), T, he, he', by positivity,
    log_le_log (by norm_num) (by norm_num), ?_, ?_, hm⟩
  · field_simp
    norm_num
  · rw [exp_neg, show T = log 5000000 from rfl, exp_log (by norm_num)]
    norm_num

/-- Finite conditions under which the two remaining errors fit in the deficit. -/
structure Ready (k n : ℕ) (ε T : ℝ) : Prop where
  window : Window k n T ε
  width : (overhead T + 7) / prefixRate k n ≤ 1 / 200000
  length : 3 + log (3 * expectedUnforced k n) ≤ 1 / 200000 * expectedUnforced k n

theorem length_cost : ∀ᶠ z : ℝ in atTop, 3 + log (3 * z) ≤ 1 / 200000 * z := by
  have ht : Tendsto (fun z : ℝ ↦ (3 + log 3) / z + log z / z) atTop (𝓝 0) := by
    simpa only [id_eq, add_zero] using
      ((tendsto_const_nhds (x := 3 + log 3)).div_atTop tendsto_id).add
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop 0,
    ht.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 200000)] with z hz he
  rw [← add_div, div_le_iff₀ hz] at he
  rw [log_mul (by norm_num) hz.ne', ← add_assoc]
  exact he

theorem Calibration.ready (hc : Calibration ε κ T) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Ready k n ε T := by
  filter_upwards [eventual_window hc.test hc.tol, eventually_large,
    log_width.eventually_ge_atTop (200000 * (overhead T + 7))] with k hw hk hT
  filter_upwards [hw, (mean_grows hk).eventually length_cost] with n hn hl
  refine ⟨hn, (div_le_iff₀ (prefix_pos hk hn.fits)).mpr ?_, hl⟩
  linarith only [hT, (prefix_bounds hk hn.fits).1]

theorem small_loss (hc : Calibration ε κ T) (hd : Ready k n ε T)
    (hs : Shape q l ρ (expectedUnforced k n) u) (hq : (q : ℝ) ≤ expectedUnforced k n) :
    loss q l (energyCap k n) (prefixRate k n) ρ (expectedUnforced k n) T (logTilt k n) κ ≤
      1 / 50000 * expectedUnforced k n := by
  refine (loss_bound hd.window hs hq κ).trans ?_
  have he := mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add hc.slack hc.tilt) hd.width) hd.window.pos.le
  linarith only [he, hd.length]

theorem sizes (hc : Calibration ε κ T) (hu : |(s : ℝ) / N - 1| ≤ ε)
    (hq : |(q : ℝ) / N - 6 / 7| ≤ ε) (hr : r ≤ s) : Sizes s q r N :=
  ⟨hu.trans (hc.small.trans (by norm_num)), hq.trans (hc.small.trans (by norm_num)), hr⟩

theorem cap_decay (hc : Calibration ε κ T) (hd : Ready k n ε T)
    (hu : |(s : ℝ) / expectedUnforced k n - 1| ≤ ε)
    (hq : |(q : ℝ) / expectedUnforced k n - 6 / 7| ≤ ε) (hr : r ≤ s) :
    momentCap n s q r (energyCap k n) (prefixRate k n)
        (rho n k (prefixCount k n) (s + q)) (expectedUnforced k n)
        (↑(q + r : ℕ) / expectedUnforced k n) T (logTilt k n) κ ≤
      exp (-(1 / 50000) * expectedUnforced k n) := by
  have hw := hd.window
  have hg := sizes hc hu hq hr
  obtain ⟨ha, hb, hq', _, hq'', hs⟩ := hg.range hw.size
  have hm := hw.shape hc.small hg
  have hp := (prefix_small hw.large hw.fits).trans (by norm_num : (1 : ℝ) / 40 ≤ 1 / 2)
  refine (cap_upper hm hp (mean_eq hw.large.hk hw.fits) hq' hs hr _ _ _ _).trans
    (exp_le_exp.mpr ?_)
  have hh : (r : ℝ) / s ≤ 1 := (div_le_one (Nat.cast_pos.mpr hs)).mpr (Nat.cast_le.mpr hr)
  have he := hc.margin _ _ _ _ (hw.stable _ ha hb) hq hu (by positivity) hh
  linarith only [mul_lt_mul_of_pos_left he hw.pos, small_loss hc hd hm hq'']

theorem pair_decay (hc : Calibration ε κ T) (hd : Ready k n ε T)
    (x : Assignment n) (hu : |(U.card : ℝ) / expectedUnforced k n - 1| ≤ ε)
    (hq : |(q : ℝ) / expectedUnforced k n - 6 / 7| ≤ ε) (hr : r ≤ U.card) :
    numerator k (prefixCount k n) x ε κ (expectedUnforced k n) (energyCap k n) U q r ≤
      setMass (exp (-prefixRate k n)) U * exp (-(1 / 50000) * expectedUnforced k n) := by
  have hg := sizes hc hu hq hr
  refine (numerator_le (hd.window.bounds hg) (hd.window.shape hc.small hg) x ε κ _).trans ?_
  exact mul_le_mul_of_nonneg_left (cap_decay hc hd hu hq hr)
    (setMass_pos (prefix_pos hd.window.large hd.window.fits) _).le

end

end

end Papers.arxiv_2611_05981.Witness
