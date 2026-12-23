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

public import Papers.arxiv_2611_05981.PinDisintegration

/-!
# Uniform laws on finite sets of feasible assignments
-/

namespace Papers.arxiv_2611_05981.Pinning

public section

noncomputable section

open Finset Real CoreLaw

variable {A B : Type} [Fintype A] [Fintype B] [Inhabited A] {S : Finset A}

/-- A point mass. -/
@[expose] def point (b : B) : CoreLaw.Dist B := imageLaw fair (fun _ ↦ b)

theorem E_point (b : B) (f : B → ℝ) : E (point b) f = f b := by
  rw [point, E_image, E_const]

open scoped Classical in
/-- Uniform sampling from a finite set with a default value for an empty set. -/
@[expose] def uniformSet (S : Finset A) : CoreLaw.Dist A :=
  if h : S.Nonempty then
    { wt := fun x ↦ if x ∈ S then (S.card : ℝ)⁻¹ else 0
      pos := fun _ ↦ ite_nonneg (by positivity) le_rfl
      total := by
        have hp := card_pos.mpr h
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
          mul_inv_cancel₀ (by positivity)] }
  else point default

open scoped Classical in
theorem uniform_wt (hS : S.Nonempty) (x : A) :
    (uniformSet S).wt x = if x ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  rw [uniformSet, dite_eq_left hS]

theorem uniform_support (hS : S.Nonempty) {x : A} :
    0 < (uniformSet S).wt x ↔ x ∈ S := by
  classical
  have hp := card_pos.mpr hS
  rw [uniform_wt hS]
  by_cases h : x ∈ S
  · simp only [h, ↓reduceIte, iff_true]
    positivity
  simp [h]

theorem uniform_E (hS : S.Nonempty) (f : A → ℝ) :
    E (uniformSet S) f = (∑ x ∈ S, f x) / S.card := by
  classical
  simp only [E, uniform_wt hS, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
    univ_inter, ← mul_sum, div_eq_inv_mul]

open scoped Classical in
theorem uniform_pr (hS : S.Nonempty) (P : A → Prop) :
    (uniformSet S).pr P = (S.filter P).card / (S.card : ℝ) := by
  rw [← E_indicator, uniform_E hS, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem uniform_small (hS : S.Nonempty) {a : ℝ} (h : exp a ≤ S.card) (x : A) :
    (uniformSet S).wt x ≤ exp (-a) := by
  classical
  rw [uniform_wt hS, exp_neg]
  split
  · simpa only [one_div] using one_div_le_one_div_of_le (exp_pos a) h
  · positivity

end

end

end Papers.arxiv_2611_05981.Pinning
