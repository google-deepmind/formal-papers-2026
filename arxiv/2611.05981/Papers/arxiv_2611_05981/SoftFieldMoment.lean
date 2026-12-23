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

public import Papers.arxiv_2611_05981.SoftFieldUpdate
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The unfrozen mass in the soft-field recursion

Symmetry pairs each field with its negative. This identifies the two
cumulants of the Poisson sum. Their exponentials multiply when taking
the difference of two independent copies, giving the exact update for
the hyperbolic cosine moment.
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

open Real

variable {A : Type} [Countable A] {p y : A → ℝ} {b d : ℝ}

/-- Hyperbolic cosine moment of the difference of independent copies. -/
theorem difference_u (hb : HasSum (fun i ↦ p i * exp (y i)) b)
    (hd : HasSum (fun i ↦ p i * exp (-y i)) d) (c : ℝ) :
    (difference p y c).u = c * (b * d) := by
  have hp := hb.mul hd (summable_mul_of_summable_norm hb.summable.norm hd.summable.norm)
  have hm := hd.mul hb (summable_mul_of_summable_norm hd.summable.norm hb.summable.norm)
  have ht := ((hp.add hm).mul_left (c / 2))
  have he : c / 2 * (b * d + d * b) = c * (b * d) := by ring
  rw [he] at ht
  unfold Law.u
  apply HasSum.tsum_eq
  refine ht.congr_fun ?_
  intro i
  simp only [difference, cosh_eq, neg_sub]
  simp only [sub_eq_add_neg, exp_add]
  ring

variable {L : Law}

/-- Negative-shift cumulant by averaging opposite fields. -/
theorem Regular.tilt_minus (h : Regular L) :
    (∑' i, L.intensity i * (exp (-L.jump i) - 1)) = -L.h / 2 := by
  let F (i : L.Sample) := L.intensity i * (exp (-L.jump i) - 1)
  have hs : Summable F := by
    simpa only [F, mul_sub, mul_one] using h.jump_minus.sub h.p_finite
  obtain ⟨e, he, hv⟩ := h.symm
  have ht (i : L.Sample) : F i + F (e i) = -(L.mass i * ratio (L.value i)) := by
    simp only [F, Law.intensity, Law.jump, he, hv, mul_sub, mul_one, mul_assoc, minus_eq]
    have hw := w_add_neg (L.value i)
    rw [cosh_eq] at hw
    linear_combination -L.mass i * hw
  have ht' := hs.tsum_add (hs.comp_injective e.injective)
  simp only [Function.comp_apply, ht, tsum_neg, e.tsum_eq] at ht'
  change (∑' i, F i) = -L.h / 2
  unfold Law.h
  linarith only [ht']

/-- Positive-shift cumulant by averaging opposite fields. -/
theorem Regular.tilt_plus (h : Regular L) :
    (∑' i, L.intensity i * (exp (L.jump i) - 1)) = L.u - L.h / 2 := by
  let F (i : L.Sample) := L.intensity i * (exp (L.jump i) - 1)
  have hs : Summable F := by
    simpa only [F, mul_sub, mul_one] using h.jump_plus.sub h.p_finite
  obtain ⟨e, he, hv⟩ := h.symm
  have ht (i : L.Sample) : F i + F (e i) =
      2 * (L.mass i * Real.cosh (L.value i)) - L.mass i * ratio (L.value i) := by
    simp only [F, Law.intensity, Law.jump, he, hv, mul_sub, mul_one, mul_assoc, plus_eq,
      neg_neg, cosh_eq]
    have hw := w_add_neg (L.value i)
    rw [cosh_eq] at hw
    linear_combination -L.mass i * hw
  have ht' := hs.tsum_add (hs.comp_injective e.injective)
  simp only [Function.comp_apply, ht, e.tsum_eq] at ht'
  rw [(h.cosh.mul_left 2).tsum_sub h.h_finite, tsum_mul_left] at ht'
  change (∑' i, F i) = L.u - L.h / 2
  unfold Law.u Law.h
  linarith only [ht']

/-- Laplace transform at one of the nonnegative Poisson shift. -/
theorem Regular.cloud_minus (h : Regular L) :
    HasSum (fun x ↦ weight L.intensity x * exp (-shift L.jump x)) (exp (-L.h / 2)) := by
  have hm := weight_exp_sum (a := fun i ↦ -L.jump i) h.p_nonneg h.p_finite h.jump_minus
  rw [h.tilt_minus] at hm
  simpa only [shift, Finset.sum_neg_distrib] using hm

/-- The recursion for the scaled unfrozen probability from Definition 4.2. -/
theorem update_u (h : Regular L) (β : ℝ) :
    (update β L).u = β * exp L.u := by
  have hp := weight_exp_sum h.p_nonneg h.p_finite h.jump_plus
  rw [h.tilt_plus] at hp
  rw [update, difference_u hp h.cloud_minus, mul_assoc, ← exp_add, ← exp_add]
  congr 2
  ring

end

end Papers.arxiv_2611_05981.SoftField
