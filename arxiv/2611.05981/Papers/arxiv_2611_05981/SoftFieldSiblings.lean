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

public import Papers.arxiv_2611_05981.SoftFieldFinite
import Mathlib.Tactic.Linarith

/-!
# The sibling factor and preservation of finite-width invariants
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {L : Law} {P : Params}

private theorem single_free_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) :
    ((d : ℝ) + 1) * x * (1 - x) ^ d ≤ 1 := by
  induction d with
  | zero => simpa using hx.2
  | succ d ih =>
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx.2)
    have h' := mul_le_of_le_one_right hx.1 (pow_le_one₀ (n := d + 1)
      (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1))
    rw [Nat.cast_succ, pow_succ]
    rw [pow_succ] at h'
    linarith only [h, h']

theorem Valid.single_free (h : Valid P L) : P.siblings L * L.u ≤ P.rate := by
  have hd : ((P.d - 1 : ℕ) : ℝ) + 1 = P.d := by
    rw [Nat.cast_sub P.degree, Nat.cast_one, sub_add_cancel]
  have ht := single_free_le h.unit (P.d - 1)
  rw [hd] at ht
  have hh := mul_le_mul_of_nonneg_right ht P.pos.le
  rw [one_mul] at hh
  refine le_trans (le_of_eq ?_) hh
  have hp := P.S_pos
  unfold Params.siblings
  calc
    _ = (1 - L.u / P.S) ^ (P.d - 1) * (L.u / P.S * P.S) := by rw [div_mul_cancel₀ _ hp.ne']
    _ = _ := by unfold Params.S; ring

theorem Regular.clip_u_le (h : Regular L) (T : ℝ) : (L.clip T).u ≤ L.u :=
  (h.clip T).cosh.tsum_le_tsum (fun i ↦
    mul_le_mul_of_nonneg_right (h.clip_le T i).2 (cosh_pos _).le) h.cosh

theorem Valid.step (h : Valid P L) : Valid P (P.step L) := by
  refine ⟨h.raw.clip _, clip_window _ _, (h.raw.clip_u_le _).trans ?_⟩
  rw [h.raw_u, Params.beta, mul_assoc, ← exp_add]
  exact mul_le_of_le_one_right P.S_pos.le (exp_le_one_iff.mpr
    (by linarith only [h.single_free]))

theorem Params.valid (P : Params) (r : ℕ) : Valid P (P.path r) := by
  induction r with
  | zero =>
    rw [path]
    refine ⟨frozen_regular, frozen_window _, ?_⟩
    simpa only [Law.u, frozen, zero_mul, tsum_zero] using P.S_pos.le
  | succ r ih =>
    rw [path]
    exact ih.step

/-- A union bound for the loss from excluding a second unfrozen child. -/
theorem Valid.sibling_loss (h : Valid P L) :
    1 - P.siblings L ≤ L.u / P.rate := by
  have hx := h.unit
  have he := one_add_mul_le_pow (show -2 ≤ -(L.u / P.S) by linarith only [hx.2]) (P.d - 1)
  have hh : ((P.d - 1 : ℕ) : ℝ) ≤ P.d := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hd : (P.d : ℝ) * (L.u / P.S) = L.u / P.rate := by
    have hr := P.pos
    have hp : 0 < (P.d : ℝ) := Nat.cast_pos.mpr P.degree
    unfold Params.S
    field_simp
  rw [← hd]
  unfold Params.siblings
  rw [sub_eq_add_neg (1 : ℝ) (L.u / P.S)]
  linarith only [he, mul_le_mul_of_nonneg_right hh hx.1]

theorem Valid.potential_loss (h : Valid P L) :
    L.h - (L.scale (P.siblings L)).h ≤ 2 * exp P.T * L.h ^ 2 / P.rate := by
  have hr := P.pos
  have hh := h.reg.h_nonneg
  have he : L.u ≤ exp P.T * (2 * L.h) := (h.window.u_le h.reg).trans
    (mul_le_mul_of_nonneg_left h.reg.total_le (exp_pos _).le)
  rw [Law.scale_h, ← one_sub_mul]
  refine (mul_le_mul_of_nonneg_right (h.sibling_loss.trans
    (div_le_div_of_nonneg_right he hr.le)) hh).trans_eq ?_
  ring

end

end

end Papers.arxiv_2611_05981.SoftField
