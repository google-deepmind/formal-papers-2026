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

public import Papers.arxiv_2611_05981.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Independent retention coins for Algorithm 1

The depth-one variables form the set `V`. A true bit retains a subtree,
while a false bit freezes it. We extend the draw by false bits elsewhere
so that the outcome is an assignment on the original variable set.
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n : ℕ}

/-- Product mass of the retention bits, with success probability zero off `V`. -/
@[expose] def coinMass (V : Finset (Fin n)) (θ : ℝ) (b : Assignment n) : ℝ :=
  ∏ i, if b i then (if i ∈ V then θ else 0) else 1 - (if i ∈ V then θ else 0)

theorem coinMass_nonneg (V : Finset (Fin n)) {θ : ℝ} (hp : θ ∈ Set.Icc (0 : ℝ) 1)
    (b : Assignment n) : 0 ≤ coinMass V θ b := by
  refine prod_nonneg fun i _ ↦ ?_
  have hi : (if i ∈ V then θ else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    split
    exacts [hp, ⟨le_rfl, zero_le_one⟩]
  split
  exacts [hi.1, sub_nonneg.mpr hi.2]

/-- Every draw of positive mass is false outside the set of retention coins. -/
theorem coinMass_off {V : Finset (Fin n)} {θ : ℝ} {b : Assignment n}
    (hb : 0 < coinMass V θ b) {i : Fin n} (hi : i ∉ V) : b i = false := by
  by_contra h
  exact hb.ne' (prod_eq_zero (mem_univ i) (by simp [hi, h]))

/-- Prescribing any collection of retention bits has the product probability. -/
theorem coinMass_cylinder {V A : Finset (Fin n)} (hA : A ⊆ V) {θ : ℝ}
    (_hp : θ ∈ Set.Icc (0 : ℝ) 1) (a : Assignment n) :
    (∑ b : Assignment n with ∀ i ∈ A, b i = a i, coinMass V θ b) =
      ∏ i ∈ A, if a i then θ else 1 - θ := by
  let p (i : Fin n) := if i ∈ V then θ else 0
  let g (i : Fin n) (t : Bool) :=
    if i ∈ A ∧ t ≠ a i then (0 : ℝ) else if t then p i else 1 - p i
  have he (b : Assignment n) :
      (if ∀ i ∈ A, b i = a i then coinMass V θ b else 0) = ∏ i, g i (b i) := by
    split
    · next hb =>
      refine prod_congr rfl fun i _ ↦ ?_
      have hn : ¬(i ∈ A ∧ b i ≠ a i) := fun h ↦ h.2 (hb i h.1)
      simp only [g, ite_eq_right hn, p]
    · next hb =>
      push Not at hb
      obtain ⟨i, hi, hne⟩ := hb
      exact (prod_eq_zero (mem_univ i) (by simp [g, hi, hne])).symm
  rw [sum_filter]
  simp only [he]
  rw [← Fintype.prod_sum g]
  have hs (i : Fin n) :
      (∑ t, g i t) = if i ∈ A then (if a i then θ else 1 - θ) else 1 := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ A
    · cases ha : a i <;> simp [g, p, hi, hA hi, ha]
    · simp [g, hi]
  simp only [hs, ← prod_filter, filter_mem_eq_inter, univ_inter]

/-- The product law has total mass one for every admissible parameter. -/
theorem sum_coinMass (V : Finset (Fin n)) {θ : ℝ} (hp : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ b, coinMass V θ b = 1 := by
  simpa using coinMass_cylinder (empty_subset V) hp (fun _ ↦ false)

end

end

end Papers.arxiv_2611_05981.Reveal
