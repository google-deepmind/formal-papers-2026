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
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite small-set Cheeger inequality

For Lemma 7.9 we work with a symmetric stochastic matrix on the full state
space. The expansion hypothesis is needed only on subsets of the allowed
states of size at most `L`. We prove the coarea inequality by removing the
lowest layer of a finite nonnegative function, then sum a quadratic estimate
on each ordered pair of states.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A]
  {P : A → A → ℝ} {G : Finset A} {L c : ℝ}

/-- Removing a constant layer changes variation only across the boundary.
Symmetry makes the two orientations of the cut contribute equally. -/
private theorem remove_layer (hs : ∀ x y, P x y = P y x)
    (S : Finset A) (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) (hz : ∀ x ∉ S, f x = 0)
    (t : ℝ) (ht : ∀ x ∈ S, t ≤ f x) :
    let h := fun x ↦ if x ∈ S then f x - t else 0
    (∑ x, ∑ y, P x y * |f x - f y|) =
      (∑ x, ∑ y, P x y * |h x - h y|) + 2 * t * ∑ x ∈ S, ∑ y ∈ Sᶜ, P x y := by
  intro h
  let E (x y : A) := if x ∈ S then if y ∈ Sᶜ then P x y else 0 else 0
  have hcut : (∑ x, ∑ y, E x y) = ∑ x ∈ S, ∑ y ∈ Sᶜ, P x y := by
    simp only [E, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
  have hedge (x y : A) :
      P x y * |f x - f y| = P x y * |h x - h y| + t * (E x y + E y x) := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp [h, E, hx, hy]
    · simp [h, E, hx, hy, hz y hy, abs_of_nonneg (hf x),
        abs_of_nonneg (sub_nonneg.mpr (ht x hx))]
      ring
    · rw [abs_sub_comm, abs_sub_comm (h x)]
      simp [h, E, hx, hy, hz x hx, abs_of_nonneg (hf y),
        abs_of_nonneg (sub_nonneg.mpr (ht y hy)), hs x y]
      ring
    · simp [h, E, hx, hy, hz x hx, hz y hy]
  simp only [hedge, sum_add_distrib, ← mul_sum]
  rw [show (∑ x, ∑ y, E y x) = ∑ x, ∑ y, E x y from sum_comm, hcut]
  ring

/-- Finite coarea inequality on a set satisfying the size cutoff. -/
private theorem coarea (hs : ∀ x y, P x y = P y x)
    (hexp : ∀ S : Finset A, S ⊆ G → (S.card : ℝ) ≤ L →
      c * S.card ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, P x y)
    (S : Finset A) (hS : S ⊆ G) (hL : (S.card : ℝ) ≤ L)
    (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) (hz : ∀ x ∉ S, f x = 0) :
    2 * c * (∑ x, f x) ≤ ∑ x, ∑ y, P x y * |f x - f y| := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨a, ha, hmin⟩ := S.exists_min_image f hne
      let h (x : A) := if x ∈ S then f x - f a else 0
      have hh (x : A) : 0 ≤ h x := by
        unfold h
        split
        · exact sub_nonneg.mpr (hmin x ‹x ∈ S›)
        · exact le_rfl
      have hzero (x : A) (hx : x ∉ S.erase a) : h x = 0 := by
        by_cases he : x = a
        · simp [h, he]
        · exact ite_eq_right fun hm ↦ hx (mem_erase.mpr ⟨he, hm⟩)
      have hi := ih _ (erase_ssubset ha) ((erase_subset a S).trans hS)
        ((Nat.cast_le.mpr (card_le_card (erase_subset a S))).trans hL) h hh hzero
      have hsum : (∑ x, f x) = (∑ x, h x) + S.card * f a := by
        have hid (x : A) : f x = h x + if x ∈ S then f a else 0 := by
          by_cases hx : x ∈ S
          · simp [h, hx]
          · simp [h, hx, hz x hx]
        calc
          _ = ∑ x, (h x + if x ∈ S then f a else 0) := sum_congr rfl fun x _ ↦ hid x
          _ = _ := by
            rw [sum_add_distrib, sum_ite_mem univ S (fun _ ↦ f a), univ_inter,
              sum_const, nsmul_eq_mul]
      rw [hsum, remove_layer hs S f hf hz (f a) hmin, mul_add]
      apply add_le_add hi
      have he := mul_le_mul_of_nonneg_left (hexp S hS hL) (hf a)
      linarith
    · have he (x : A) := hz x (fun hx ↦ hne ⟨x, hx⟩)
      simp [he]

/-- The quadratic estimate used in the Cauchy–Schwarz step. -/
private theorem quadratic {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) :
    c * |a ^ 2 - b ^ 2| ≤ (a - b) ^ 2 + (c ^ 2 / 2 * a ^ 2 + c ^ 2 / 2 * b ^ 2) := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  nlinarith only [sq_abs (a - b), sq_nonneg (|a - b| - c * (a + b) / 2),
    sq_nonneg (c * (a - b))]

omit [DecidableEq A] in
private theorem variation_bound (hp : ∀ x y, 0 ≤ P x y)
    (hs : ∀ x y, P x y = P y x) (hr : ∀ x, ∑ y, P x y = 1)
    (g : A → ℝ) (hg : ∀ x, 0 ≤ g x) (c : ℝ) :
    c * (∑ x, ∑ y, P x y * |g x ^ 2 - g y ^ 2|) ≤
      (∑ x, ∑ y, P x y * (g x - g y) ^ 2) + c ^ 2 * (∑ x, g x ^ 2) := by
  let E (x y : A) := P x y * (c ^ 2 / 2 * g x ^ 2)
  have hsum : (∑ x, ∑ y, E x y) = c ^ 2 / 2 * ∑ x, g x ^ 2 := by
    simp only [E, ← sum_mul, hr, one_mul, mul_sum]
  calc
    _ ≤ ∑ x, ∑ y, (P x y * (g x - g y) ^ 2 + (E x y + E y x)) := by
      rw [mul_sum]
      refine sum_le_sum fun x _ ↦ ?_
      rw [mul_sum]
      refine sum_le_sum fun y _ ↦ ?_
      unfold E
      rw [hs y x, mul_left_comm, ← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (quadratic (hg x) (hg y) c) (hp x y)
    _ = _ := by
      simp only [sum_add_distrib]
      rw [show (∑ x, ∑ y, E y x) = ∑ x, ∑ y, E x y from sum_comm, hsum]
      ring

/-- Lemma 7.9, the Cheeger estimate for functions supported on at most `L`
allowed states. The right side counts each undirected edge twice. -/
theorem cheeger (hp : ∀ x y, 0 ≤ P x y) (hs : ∀ x y, P x y = P y x)
    (hr : ∀ x, ∑ y, P x y = 1) (hc : 0 ≤ c)
    (hexp : ∀ S : Finset A, S ⊆ G → (S.card : ℝ) ≤ L →
      c * S.card ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, P x y)
    (g : A → ℝ) (hg : ∀ x, 0 ≤ g x) (hG : ∀ x, 0 < g x → x ∈ G)
    (hL : ((univ.filter fun x ↦ 0 < g x).card : ℝ) ≤ L) :
    c ^ 2 * (∑ x, g x ^ 2) ≤ ∑ x, ∑ y, P x y * (g x - g y) ^ 2 := by
  have h := coarea hs hexp _ (fun x hx ↦ hG x (mem_filter.mp hx).2) hL
    (fun x ↦ g x ^ 2) (fun x ↦ sq_nonneg _) (by
      intro x hx
      have hz : g x = 0 := le_antisymm (le_of_not_gt
        fun h ↦ hx (mem_filter.mpr ⟨mem_univ x, h⟩)) (hg x)
      simp [hz])
  have hv := (mul_le_mul_of_nonneg_left h hc).trans (variation_bound hp hs hr g hg c)
  linarith only [hv]

end

end Papers.arxiv_2611_05981.Escape
