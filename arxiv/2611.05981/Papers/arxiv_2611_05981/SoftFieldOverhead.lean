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

public import Papers.arxiv_2611_05981.SoftFieldVolume
import Mathlib.Tactic.Linarith

/-!
# Accumulation of the expected update size through the stopping depth
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {X : MarkedLaw} {P : Params} {b θ : ℝ} {r s : ℕ}

/-- Per-layer upper bound for the ratio of weighted size to mass. -/
@[expose] def Params.factor (P : Params) (b : ℝ) :=
  (1 + 2 * b) * (1 + 4 * exp P.T * (10 * (1 + b)))

theorem Params.factor_ge (P : Params) {b : ℝ} (hb : 0 ≤ b) : 1 ≤ P.factor b :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))

theorem Measured.parent_volume (h : Measured P X) (ht : 2 ≤ P.T)
    (hx : X.law.h ≤ b) :
    (X.parent P).volume ≤
      (X.parent P).law.total * ((1 + 4 * exp P.T * (10 * (1 + b))) * (1 + X.volume)) := by
  let m := (X.parent P).law.total
  have hm : 0 ≤ m := h.parent.valid.reg.total_nonneg
  have hv := h.volume_nonneg
  have hh := h.valid.reg.h_nonneg
  have hb := hh.trans hx
  have hr : P.siblings X.law * (P.raw X.law).total ≤ m * (10 * (1 + b)) := by
    refine (mul_le_of_le_one_left h.valid.raw.total_nonneg h.valid.siblings.2).trans ?_
    have hu : (P.raw X.law).total ≤ m * (10 * (1 + X.law.h)) :=
      (div_le_iff₀ (by positivity)).mp (h.valid.central ht)
    exact hu.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hx) (by norm_num)) hm)
  have hc := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4 * exp P.T * X.volume)
  refine h.volume_step.trans ?_
  change m + _ ≤ m * _
  linarith only [hc, mul_nonneg hm hv,
    show 0 ≤ m * (4 * exp P.T * (10 * (1 + b))) by positivity]

/-- The last intermediate layer may be thinned. Its output potential
after thinning is what enters the volume estimate. -/
theorem Measured.thinned_volume (h : Measured P X) (ht : 2 ≤ P.T)
    (hx : X.law.h ≤ b) (hc : θ ∈ Set.Icc (0 : ℝ) 1)
    (hy : (((X.parent P).scale θ).law).h ≤ b) :
    1 + ((X.parent P).scale θ).volume ≤ P.factor b * (1 + X.volume) := by
  let A := (1 + 4 * exp P.T * (10 * (1 + b))) * (1 + X.volume)
  have hb := h.valid.reg.h_nonneg.trans hx
  have hv := h.volume_nonneg
  have he : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right hv)
  have hm := (h.parent.scale hc).valid.reg.total_le.trans
    (mul_le_mul_of_nonneg_left hy (by norm_num))
  change ((X.parent P).law.scale θ).total ≤ _ at hm
  rw [Law.scale_total] at hm
  rw [MarkedLaw.scale_volume, Params.factor, mul_assoc (1 + 2 * b)]
  change _ ≤ (1 + 2 * b) * A
  have he' : θ * (X.parent P).volume ≤ 2 * b * A := by
    refine (mul_le_mul_of_nonneg_left (h.parent_volume ht hx) hc.1).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (zero_le_one.trans he)
  linarith only [he, he']

theorem Tuned.prefix_volume (h : Tuned P b r θ) (ht : 2 ≤ P.T) (hs : s < r) :
    1 + (P.marked s).volume ≤ P.factor b ^ s := by
  induction s with
  | zero => simp [Params.marked, boundary_volume]
  | succ s ih =>
    have hx := (h.before s (by omega)).le
    have hy := (h.before _ hs).le
    rw [← P.marked_law] at hx hy
    rw [Params.marked] at hy ⊢
    have he := (P.measured s).thinned_volume ht hx (show (1 : ℝ) ∈ Set.Icc 0 1 from
      ⟨zero_le_one, le_rfl⟩) (by simpa only [MarkedLaw.scale, Law.scale_h, one_mul] using hy)
    rw [MarkedLaw.scale_volume, one_mul] at he
    rw [pow_succ']
    exact he.trans (mul_le_mul_of_nonneg_left (ih (by omega))
      (zero_le_one.trans (P.factor_ge ((P.measured s).valid.reg.h_nonneg.trans hx))))

theorem Tuned.input_volume (h : Tuned P b r θ) (ht : 2 ≤ P.T) :
    1 + ((P.marked r).scale θ).volume ≤ P.factor b ^ r := by
  cases r with
  | zero => exact (Nat.lt_irrefl 0 h.pos).elim
  | succ s =>
    have hx := (h.before s (by omega)).le
    have hy := h.hit.le
    rw [← P.marked_law] at hx hy
    rw [Params.marked] at hy ⊢
    rw [pow_succ']
    refine ((P.measured s).thinned_volume ht hx h.coin hy).trans ?_
    exact mul_le_mul_of_nonneg_left (h.prefix_volume ht (Nat.lt_succ_self _))
      (zero_le_one.trans (P.factor_ge ((P.measured s).valid.reg.h_nonneg.trans hx)))

/-- Root histories after thinning the depth-one subtrees and performing
the last step with no further thinning. -/
@[expose] def Params.output (P : Params) (r : ℕ) (θ : ℝ) :=
  ((P.marked r).scale θ).parent P

theorem Tuned.output_measured (h : Tuned P b r θ) : Measured P (P.output r θ) :=
  ((P.measured r).scale h.coin).parent

theorem Tuned.output_volume (h : Tuned P b r θ) (ht : 2 ≤ P.T) :
    (P.output r θ).volume ≤ (P.output r θ).law.total * P.factor b ^ (r + 1) := by
  have hi := (P.measured r).scale h.coin
  have hx : ((P.marked r).scale θ).law.h ≤ b := by
    change ((P.marked r).law.scale θ).h ≤ b
    rw [P.marked_law]
    exact h.hit.le
  have hb := hi.valid.reg.h_nonneg.trans hx
  rw [pow_succ']
  refine (hi.parent_volume ht hx).trans (mul_le_mul_of_nonneg_left ?_
    h.output_measured.valid.reg.total_nonneg)
  exact mul_le_mul (le_mul_of_one_le_left (by positivity)
    (le_add_of_nonneg_right (by positivity))) (h.input_volume ht)
      (add_nonneg zero_le_one hi.volume_nonneg) (zero_le_one.trans (P.factor_ge hb))

end

end

end Papers.arxiv_2611_05981.SoftField
