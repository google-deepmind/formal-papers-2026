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

public import Papers.arxiv_2611_05981.SoftFieldOrder
import Mathlib.Tactic.Linarith

/-!
# Poisson comparison and potential contraction for the full update
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

/-- The positive shift, with half of the potential normalization. -/
@[expose] def Law.lift (L : Law) (f : ℝ → ℝ) (t : ℝ) :=
  exp (L.h / 2) * applyShifts (weight L.intensity) (shift L.jump) f t

variable {L R : Law} {f g : ℝ → ℝ} {β β' : ℝ}

theorem Regular.lift_test (h : Regular L) (hf : Test f) : Test (L.lift f) :=
  (hf.shifts (weight_nonneg h.p_nonneg) (weight_total h.p_nonneg h.p_finite).summable
    (shift L.jump)).scale (exp_pos _).le

theorem Regular.lift_mono (h : Regular L) (hf : Test f) (hg : Test g)
    (he : ∀ t, f t ≤ g t) (t : ℝ) : L.lift f t ≤ L.lift g t :=
  mul_le_mul_of_nonneg_left (applyShifts_mono (weight_nonneg h.p_nonneg)
    (weight_total h.p_nonneg h.p_finite).summable hf hg he _ _) (exp_pos _).le

/-- The difference of two independent copies acts by two lifts with a
reflection between them. The outer sample supplies the positive sign. -/
theorem Regular.pair_update (h : Regular L) (hβ : 0 ≤ β) (hf : Test f) :
    (update β L).pair f = β * L.lift (fun z ↦ L.lift (fun t ↦ f (-t)) (-z)) 0 := by
  have hr := update_regular h hβ
  have hs := hf.weighted_sum hr.nonneg hr.finite (update β L).value
  refine hs.tsum_prod.trans ?_
  simp only [update, difference, Law.lift, applyShifts, zero_add, neg_add_rev, neg_neg,
    ← tsum_mul_left]
  refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
  rw [show -(shift L.jump j) + shift L.jump i = shift L.jump i - shift L.jump j by ring,
    show exp L.h = exp (L.h / 2) * exp (L.h / 2) by rw [← exp_add, add_halves]]
  ring

/-- Lemma 4.5 for bounded tests, allowing the scale factor to increase too. -/
theorem Precedes.update_le (h : Precedes L R) (hl : Regular L) (hr : Regular R)
    (hb : 0 ≤ β) (he : β ≤ β') : Precedes (update β L) (update β' R) := by
  intro f hf
  rw [hl.pair_update hb hf, hr.pair_update (hb.trans he) hf]
  have hfl := (hl.lift_test hf.reflect).reflect
  have hfr := (hr.lift_test hf.reflect).reflect
  have ht := hl.lift_mono hfl hfr (fun t ↦ h.cloud_le hl hr hf.reflect (-t)) 0
  exact mul_le_mul he (ht.trans (h.cloud_le hl hr hfr 0)) (hl.lift_test hfl |>.nonneg 0)
    (hb.trans he)

/-- The change in potential is at most the change in total mass. -/
theorem Precedes.contraction (h : Precedes L R) (hl : Regular L) (hr : Regular R)
    (hb : 0 ≤ β) :
    0 ≤ (update β R).h - (update β L).h ∧
    (update β R).h - (update β L).h ≤ β * exp R.h * (R.h - L.h) := by
  have hs := h.update_le hl hr hb le_rfl
  have hg := hs.gap_le (update_regular hl hb) (update_regular hr hb)
  rw [update_mass hl, update_mass hr] at hg
  have ha := mul_le_mul_of_nonneg_left (add_one_le_exp (L.h - R.h))
    (mul_nonneg hb (exp_pos R.h).le)
  rw [mul_assoc β _ (exp _), ← exp_add, add_sub_cancel] at ha
  exact ⟨sub_nonneg.mpr hs.h_le, by linarith only [hg, ha]⟩

end

end

end Papers.arxiv_2611_05981.SoftField
