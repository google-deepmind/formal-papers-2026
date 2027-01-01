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

public import Papers.arxiv_2611_05981.SoftFieldEnvelope
import Mathlib.Tactic.Linarith

/-!
# Tracking the window loss with a first-moment reserve
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {s r : ℕ} {P : Params}

/-- Error at depth r+1 with a first-moment reserve for the remaining
s-r truncations. The first update has no loss. -/
@[expose] def Params.loss (P : Params) (s r : ℕ) :=
  H P.gamma (r + 1) - (P.path (r + 1)).h +
    ((s : ℝ) - r) / P.T * (P.path (r + 1)).first

/-- Uniform upper bound on the additive error inside one amplification step. -/
@[expose] def Params.localLoss (P : Params) (s : ℕ) :=
  338 * exp P.T / P.rate + 52 * s / P.T

theorem Params.loss_nonneg (P : Params) (ht : 0 < P.T) (hr : r ≤ s) :
    0 ≤ P.loss s r :=
  add_nonneg (sub_nonneg.mpr (P.h_le _)) (mul_nonneg (div_nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr hr)) ht.le) (P.valid _).reg.first_nonneg)

theorem Params.localLoss_nonneg (P : Params) (ht : 0 < P.T) (s : ℕ) :
    0 ≤ P.localLoss s := by
  have hp := P.pos
  unfold localLoss
  positivity

private theorem reserve {U : Law} {T a : ℝ} (h : Regular U) (ht : 0 < T) (ha : 1 ≤ a) :
    U.h - (U.clip T).h + (a - 1) / T * (U.clip T).first ≤ a / T * U.first := by
  have he := mul_le_mul_of_nonneg_left (h.clip_first T) (sub_nonneg.mpr ha)
  field_simp
  linarith only [he, h.clip_loss ht.le, (h.clip T).first_nonneg]

theorem Params.loss_step (P : Params) (ht : 0 < P.T) (hr : r < s)
    (hh : H P.gamma (r + 1) ≤ 13) :
    P.loss s (r + 1) ≤ M P.gamma (r + 2) * (P.loss s r + P.localLoss s) := by
  let L := P.path (r + 1)
  let a := ((s : ℝ) - r) / P.T
  let m := M P.gamma (r + 2)
  have hv : Valid P L := P.valid _
  have hp : 0 ≤ m := M_nonneg _ _
  have ha : 1 ≤ (s : ℝ) - r := by
    have he : (r : ℝ) + 1 ≤ s := by exact_mod_cast hr
    linarith only [he]
  have hn : 0 ≤ a := div_nonneg (zero_le_one.trans ha) ht.le
  have hL : L.h ≤ 13 := (P.h_le _).trans hh
  have hcost : L.h - (L.scale (P.siblings L)).h ≤ 338 * exp P.T / P.rate := by
    refine hv.potential_loss.trans (div_le_div_of_nonneg_right ?_ P.pos.le)
    have hx := pow_le_pow_left₀ hv.reg.h_nonneg hL 2
    linarith only [mul_le_mul_of_nonneg_right hx (exp_pos P.T).le]
  have hs : H P.gamma (r + 2) - (P.raw L).h ≤
      m * (H P.gamma (r + 1) - L.h + 338 * exp P.T / P.rate) := by
    refine (P.propagation (r + 1)).trans (mul_le_mul_of_nonneg_left ?_ hp)
    change H _ _ - (L.scale (P.siblings L)).h ≤ _
    linarith only [hcost]
  have hf : (P.raw L).first ≤ m * (L.first + 52) := by
    refine hv.raw_first.trans (mul_le_mul (P.raw_mass_le _) ?_
      (add_nonneg hv.reg.first_nonneg (by have := hv.reg.total_nonneg; positivity)) hp)
    linarith only [hv.reg.total_le, hL]
  have hw := reserve hv.raw ht ha
  have hu : a * 52 ≤ 52 * s / P.T := by
    unfold a
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) r]) ht.le
  unfold loss localLoss
  rw [Nat.cast_succ, ← sub_sub]
  change H P.gamma (r + 2) - ((P.raw L).clip P.T).h +
    ((s : ℝ) - r - 1) / P.T * ((P.raw L).clip P.T).first ≤
      m * (H P.gamma (r + 1) - L.h + a * L.first + _)
  change _ + _ ≤ a * (P.raw L).first at hw
  linarith only [hw, hs, mul_le_mul_of_nonneg_left hf hn, mul_le_mul_of_nonneg_left hu hp]

end

end

end Papers.arxiv_2611_05981.SoftField
