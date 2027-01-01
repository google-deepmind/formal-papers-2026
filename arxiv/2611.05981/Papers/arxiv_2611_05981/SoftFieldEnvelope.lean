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

public import Papers.arxiv_2611_05981.SoftFieldSiblings
public import Papers.arxiv_2611_05981.SoftFieldBands
import Mathlib.Tactic.Linarith

/-!
# A one-sided comparison with the limiting recursion
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {P : Params} {L : Law} {r : ℕ}

theorem Params.raw_precedes (P : Params) (r : ℕ)
    (h : Precedes (P.path r) (fields P.gamma r)) :
    Precedes (P.raw (P.path r)) (fields P.gamma (r + 1)) := by
  have hv := P.valid r
  have he := (hv.reg.scale_le hv.siblings.2).trans h
  rw [fields, ← P.beta_eq]
  exact he.update_le (hv.scale hv.siblings).reg (fields_regular _ _) P.beta_pos.le le_rfl

theorem Params.precedes (P : Params) (r : ℕ) :
    Precedes (P.path r) (fields P.gamma r) := by
  induction r with
  | zero => exact .refl frozen
  | succ r ih =>
    rw [path, step]
    exact ((P.valid r).raw.clip_precedes _).trans (P.raw_precedes r ih)

theorem Params.h_le (P : Params) (r : ℕ) : (P.path r).h ≤ H P.gamma r :=
  (P.precedes r).h_le

theorem Params.raw_mass_le (P : Params) (r : ℕ) :
    (P.raw (P.path r)).total ≤ M P.gamma (r + 1) :=
  (P.raw_precedes r (P.precedes r)).total_le

theorem Params.propagation (P : Params) (r : ℕ) :
    H P.gamma (r + 1) - (P.raw (P.path r)).h ≤
      M P.gamma (r + 1) * (H P.gamma r - ((P.path r).scale (P.siblings (P.path r))).h) := by
  have hv := P.valid r
  have he := (hv.reg.scale_le hv.siblings.2).trans (P.precedes r)
  have h := (he.contraction (hv.scale hv.siblings).reg (fields_regular _ _) P.beta_pos.le).2
  rw [M, H, fields, ← P.beta_eq, update_mass (fields_regular _ _)]
  exact h

theorem Valid.raw_first (h : Valid P L) :
    (P.raw L).first ≤ (P.raw L).total * (L.first + 2 * L.total) := by
  refine ((h.scale h.siblings).reg.update_first P.beta_pos.le).trans
    (mul_le_mul_of_nonneg_left ?_ h.raw.total_nonneg)
  rw [Law.scale_first, Law.scale_total]
  exact add_le_add (mul_le_of_le_one_left h.reg.first_nonneg h.siblings.2)
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h.reg.total_nonneg h.siblings.2)
      (by norm_num))

/-- At the first step every nonzero history has zero field. The sibling
exclusion and the truncation both have zero cost. -/
theorem Params.first_step (P : Params) (ht : 0 < P.T) :
    (P.path 1).first = 0 ∧ (P.path 1).h = H P.gamma 1 := by
  have h0 : (P.path 0).total = 0 := frozen_zero
  have h₀ : (P.path 0).first = 0 := by simp [path, Law.first, frozen]
  have h : (P.raw (P.path 0)).first ≤ 0 := by
    simpa only [h0, h₀, mul_zero, add_zero] using (P.valid 0).raw_first
  have he : (P.path 1).first ≤ 0 := ((P.valid 0).raw.clip_first P.T).trans h
  have h1 := he.antisymm (P.valid 1).reg.first_nonneg
  refine ⟨h1, (P.h_le 1).antisymm ?_⟩
  have ha := P.propagation 0
  have hh : (P.path 0).h = 0 := by simp [path, Law.h, frozen]
  rw [Law.scale_h, hh, H_zero, mul_zero, sub_zero, mul_zero] at ha
  have hb : P.T * ((P.raw (P.path 0)).h - (P.path 1).h) ≤
      (P.raw (P.path 0)).first - (P.path 1).first := (P.valid 0).raw.clip_loss ht.le
  rw [h1, sub_zero] at hb
  have hc := nonpos_of_mul_nonpos_right (hb.trans h) ht
  linarith only [hc, ha]

end

end

end Papers.arxiv_2611_05981.SoftField
