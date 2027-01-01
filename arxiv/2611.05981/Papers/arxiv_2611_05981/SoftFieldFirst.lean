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

public import Papers.arxiv_2611_05981.SoftFieldJump
public import Papers.arxiv_2611_05981.SoftFieldCampbell
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Absolute and one-sided first moments of weighted fields
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {L : Law}

/-- First absolute moment without dividing by the total mass. -/
@[expose] def Law.first (L : Law) := ∑' i, L.mass i * |L.value i|

/-- Expected shift in one of the two independent clouds. -/
@[expose] def Law.shiftMean (L : Law) := ∑' i, L.intensity i * L.jump i

theorem Regular.first_nonneg (h : Regular L) : 0 ≤ L.first :=
  tsum_nonneg fun i ↦ mul_nonneg (h.nonneg i) (abs_nonneg _)

theorem Regular.first_finite (h : Regular L) :
    Summable fun i ↦ L.mass i * |L.value i| := by
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (h.nonneg i) (abs_nonneg _)) ?_
    (h.plus.add h.minus)
  intro i
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (h.nonneg i)
  rw [abs_le]
  constructor <;> linarith only [exp_pos (L.value i), exp_pos (-L.value i),
    add_one_le_exp (L.value i), add_one_le_exp (-L.value i)]

theorem Regular.shiftMean_nonneg (h : Regular L) : 0 ≤ L.shiftMean :=
  tsum_nonneg fun i ↦ mul_nonneg (h.p_nonneg i) (a_nonneg _)

theorem Regular.shiftMean_finite (h : Regular L) :
    Summable fun i ↦ L.intensity i * L.jump i := by
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (h.p_nonneg i) (a_nonneg _)) ?_ h.jump_plus
  intro i
  exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (L.jump i)]) (h.p_nonneg i)

/-- Symmetry pairs the large and small jumps, giving a unit coefficient
on the incoming moment in Lemma 4.10. -/
theorem Regular.shiftMean_le (h : Regular L) :
    2 * L.shiftMean ≤ L.first + 2 * L.total := by
  obtain ⟨e, hm, hv⟩ := h.symm
  let g (i : L.Sample) := L.intensity i * L.jump i
  have he : Summable fun i ↦ g (e i) := h.shiftMean_finite.comp_injective e.injective
  have hs : Summable g := h.shiftMean_finite
  have hi (i : L.Sample) :
      g i + g (e i) ≤ L.mass i * |L.value i| + 2 * L.mass i := by
    have hh := mul_le_mul_of_nonneg_left (jump_pair (L.value i)) (h.nonneg i)
    simp only [g, Law.intensity, Law.jump, hm, hv]
    linarith only [hh]
  have hsum := (hs.add he).tsum_le_tsum hi (h.first_finite.add (h.finite.mul_left 2))
  rw [hs.tsum_add he, e.tsum_eq, ← two_mul, h.first_finite.tsum_add (h.finite.mul_left 2),
    tsum_mul_left] at hsum
  exact hsum

theorem Regular.cloud_first (h : Regular L) :
    HasSum (fun x ↦ weight L.intensity x * shift L.jump x) L.shiftMean :=
  cloud_mean h.p_nonneg h.p_finite (fun _ ↦ a_nonneg _) h.shiftMean_finite.hasSum

theorem shift_nonneg {A : Type} {y : A → ℝ} (h : ∀ i, 0 ≤ y i) (x : Cloud A) :
    0 ≤ shift y x := Finset.sum_nonneg fun _ _ ↦ h _

theorem difference_first_le {A : Type} [Countable A] {p y : A → ℝ} {c d : ℝ}
    (hp : HasSum p 1) (hn : ∀ i, 0 ≤ p i) (hy : ∀ i, 0 ≤ y i)
    (he : HasSum (fun i ↦ p i * y i) d) (hc : 0 ≤ c) :
    (difference p y c).first ≤ c * (2 * d) := by
  have h1 := he.mul hp (summable_mul_of_summable_norm he.summable.norm hp.summable.norm)
  have h2 := hp.mul he (summable_mul_of_summable_norm hp.summable.norm he.summable.norm)
  have h := (h1.add h2).mul_left c
  rw [mul_one, one_mul, ← two_mul] at h
  have hu (x : A × A) :
      c * (p x.1 * p x.2) * |y x.1 - y x.2| ≤
        c * (p x.1 * y x.1 * p x.2 + p x.1 * (p x.2 * y x.2)) := by
    have hl := abs_sub (y x.1) (y x.2)
    rw [abs_of_nonneg (hy _), abs_of_nonneg (hy _)] at hl
    refine (mul_le_mul_of_nonneg_left hl
      (mul_nonneg hc (mul_nonneg (hn x.1) (hn x.2)))).trans_eq ?_
    ring
  have hs := Summable.of_nonneg_of_le (fun x ↦ mul_nonneg
    (mul_nonneg hc (mul_nonneg (hn x.1) (hn x.2))) (abs_nonneg _)) hu h.summable
  exact (hs.tsum_le_tsum hu h.summable).trans_eq h.tsum_eq

theorem Regular.update_first (h : Regular L) {β : ℝ} (hb : 0 ≤ β) :
    (update β L).first ≤ (update β L).total * (L.first + 2 * L.total) := by
  rw [update_mass h]
  have hc := mul_nonneg hb (exp_pos L.h).le
  exact (difference_first_le (weight_total h.p_nonneg h.p_finite) (weight_nonneg h.p_nonneg)
    (shift_nonneg (fun _ ↦ a_nonneg _)) h.cloud_first hc).trans
      (mul_le_mul_of_nonneg_left h.shiftMean_le hc)

end

end

end Papers.arxiv_2611_05981.SoftField
