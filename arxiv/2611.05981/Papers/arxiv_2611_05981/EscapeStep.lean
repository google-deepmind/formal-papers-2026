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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One step of the escape estimate in Lemma 7.9

For a lazy symmetric walk, expanding a square around the reflection of the
current value across its new mean bounds the energy by twice the decrease
in squared norm. Truncation then lets us use the small-support inequality on
a nonnegative function with total mass at most one.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset

variable {A : Type*} [Fintype A] {P : A → A → ℝ} {G : Finset A} {L c : ℝ}

/-- One application of the transition matrix to a row of masses. -/
@[expose] noncomputable def advance (P : A → A → ℝ) (f : A → ℝ) (y : A) : ℝ :=
  ∑ x, f x * P x y

private theorem square_expansion (hs : ∀ x y, P x y = P y x) (hr : ∀ x, ∑ y, P x y = 1)
    (f : A → ℝ) (y : A) (r : ℝ) :
    ∑ x, P x y * (f x - r) ^ 2 =
      (∑ x, f x ^ 2 * P x y) - 2 * r * advance P f y + r ^ 2 := by
  have hc : (∑ x, P x y) = 1 := (sum_congr rfl (fun x _ => hs x y)).trans (hr y)
  calc
    _ = ∑ x, (f x ^ 2 * P x y - 2 * r * (f x * P x y) + r ^ 2 * P x y) := by
      refine sum_congr rfl fun x _ => ?_
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hc, mul_one, advance]

private theorem total_square (hr : ∀ x, ∑ y, P x y = 1) (f : A → ℝ) :
    (∑ y, ∑ x, f x ^ 2 * P x y) = ∑ x, f x ^ 2 := by
  rw [sum_comm]
  simp only [← mul_sum, hr, mul_one]

/-- Squared norm cannot increase under a symmetric stochastic matrix. -/
theorem advance_nonexpanding (hp : ∀ x y, 0 ≤ P x y) (hs : ∀ x y, P x y = P y x)
    (hr : ∀ x, ∑ y, P x y = 1) (f : A → ℝ) :
    (∑ y, advance P f y ^ 2) ≤ ∑ x, f x ^ 2 := by
  rw [← total_square hr f]
  refine sum_le_sum fun y _ => ?_
  have h : 0 ≤ ∑ x, P x y * (f x - advance P f y) ^ 2 :=
    sum_nonneg fun x _ => mul_nonneg (hp x y) (sq_nonneg _)
  rw [square_expansion hs hr] at h
  linarith only [h]

/-- Laziness supplies at least half the mass at `y`. Keep this term in the
sum of squares around `2 * advance P f y - f y`. -/
private theorem lazy_column (hp : ∀ x y, 0 ≤ P x y) (hs : ∀ x y, P x y = P y x)
    (hr : ∀ x, ∑ y, P x y = 1) (hlazy : ∀ x, 1 / 2 ≤ P x x) (f : A → ℝ) (y : A) :
    (∑ x, P x y * (f x - f y) ^ 2) ≤
      2 * ((∑ x, f x ^ 2 * P x y) - advance P f y ^ 2) := by
  let r := 2 * advance P f y - f y
  have h : 1 / 2 * (f y - r) ^ 2 ≤ ∑ x, P x y * (f x - r) ^ 2 :=
    (mul_le_mul_of_nonneg_right (hlazy y) (sq_nonneg _)).trans
      (single_le_sum (f := fun x => P x y * (f x - r) ^ 2)
        (fun x _ => mul_nonneg (hp x y) (sq_nonneg _)) (mem_univ y))
  rw [square_expansion hs hr] at h ⊢
  unfold r at h
  linarith only [h]

/-- The energy over ordered pairs bounds the loss in squared norm from below,
with a factor of one half. -/
theorem advance_energy_le (hp : ∀ x y, 0 ≤ P x y) (hs : ∀ x y, P x y = P y x)
    (hr : ∀ x, ∑ y, P x y = 1) (hlazy : ∀ x, 1 / 2 ≤ P x x) (f : A → ℝ) :
    (∑ x, ∑ y, P x y * (f x - f y) ^ 2) ≤
      2 * ((∑ x, f x ^ 2) - ∑ y, advance P f y ^ 2) := by
  rw [sum_comm, ← total_square hr f, ← sum_sub_distrib, mul_sum]
  exact sum_le_sum fun y _ => lazy_column hp hs hr hlazy f y

private theorem truncate_square {a r : ℝ} (ha : 0 ≤ a) :
    a ^ 2 - 2 * r * a ≤ max (a - r) 0 ^ 2 := by
  rcases le_total r a with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [sq_nonneg r]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [mul_le_mul_of_nonneg_right h ha, sq_nonneg a]

private theorem truncate_norm (hL : 0 < L) (f : A → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hf1 : ∑ x, f x ≤ 1) :
    (∑ x, f x ^ 2) - 2 / L ≤ ∑ x, max (f x - 1 / L) 0 ^ 2 := by
  calc
    _ ≤ (∑ x, f x ^ 2) - 2 / L * ∑ x, f x :=
      sub_le_sub_left (mul_le_of_le_one_right (by positivity) hf1) _
    _ ≤ _ := by
      rw [mul_sum, ← sum_sub_distrib, show 2 / L = 2 * (1 / L) by ring]
      exact sum_le_sum fun x _ => truncate_square (hf x)

private theorem truncate_card (hL : 0 < L) (f : A → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hf1 : ∑ x, f x ≤ 1) :
    ((univ.filter fun x => 0 < max (f x - 1 / L) 0).card : ℝ) ≤ L := by
  let S := univ.filter fun x => 0 < max (f x - 1 / L) 0
  have h : ∑ _x ∈ S, 1 / L ≤ 1 := by
    refine le_trans (b := ∑ x ∈ S, f x) (sum_le_sum fun x hx => ?_) ?_
    · exact (sub_pos.mp ((lt_max_iff.mp (mem_filter.mp hx).2).resolve_right
        (lt_irrefl _))).le
    · exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun x _ _ => hf x)).trans hf1
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_iff₀ hL, one_mul] at h
  exact h

private theorem truncate_energy (hp : ∀ x y, 0 ≤ P x y) (f : A → ℝ) (r : ℝ) :
    (∑ x, ∑ y, P x y * (max (f x - r) 0 - max (f y - r) 0) ^ 2) ≤
      ∑ x, ∑ y, P x y * (f x - f y) ^ 2 := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  apply mul_le_mul_of_nonneg_left _ (hp x y)
  rw [sq_le_sq]
  simpa only [sub_sub_sub_cancel_right] using
    abs_max_sub_max_le_abs (f x - r) (f y - r) 0

/-- One-step contraction for a subprobability law supported on `G`, given the
small-support energy inequality. The input law may have more than `L` atoms. -/
theorem advance_sq_le (hp : ∀ x y, 0 ≤ P x y) (hs : ∀ x y, P x y = P y x)
    (hr : ∀ x, ∑ y, P x y = 1) (hlazy : ∀ x, 1 / 2 ≤ P x x) (hL : 0 < L)
    (hcheeg : ∀ g : A → ℝ, (∀ x, 0 ≤ g x) → (∀ x, 0 < g x → x ∈ G) →
      ((univ.filter fun x ↦ 0 < g x).card : ℝ) ≤ L →
      c ^ 2 * (∑ x, g x ^ 2) ≤ ∑ x, ∑ y, P x y * (g x - g y) ^ 2)
    (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) (hfG : ∀ x, 0 < f x → x ∈ G)
    (hf1 : ∑ x, f x ≤ 1) :
    (∑ y, advance P f y ^ 2) ≤
      (∑ x, f x ^ 2) - c ^ 2 / 2 * ((∑ x, f x ^ 2) - 2 / L) := by
  let g (x : A) := max (f x - 1 / L) 0
  have hg : ∀ x, 0 < g x → x ∈ G := by
    intro x hx
    have hs : 1 / L < f x := sub_pos.mp ((lt_max_iff.mp hx).resolve_right (lt_irrefl _))
    exact hfG x ((one_div_pos.mpr hL).trans hs)
  have h₁ := mul_le_mul_of_nonneg_left (truncate_norm hL f hf hf1) (sq_nonneg c)
  have h₂ := hcheeg g (fun _ => le_max_right _ _) hg (truncate_card hL f hf hf1)
  have h₃ := truncate_energy hp f (1 / L)
  have h₄ := advance_energy_le hp hs hr hlazy f
  linarith only [h₁.trans (h₂.trans (h₃.trans h₄))]

end

end Papers.arxiv_2611_05981.Escape
