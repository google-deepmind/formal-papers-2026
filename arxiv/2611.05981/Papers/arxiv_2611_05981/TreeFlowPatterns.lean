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

public import Papers.arxiv_2611_05981.TreeFlowSign
import Mathlib.Tactic.Ring

/-!
# Summing over the literal patterns of one planted clause
-/

namespace Papers.arxiv_2611_05981.TreeFlow

public section

noncomputable section

open Real SoftField Finset

variable {d : ℕ} {S : Finset (Shape d)}

/-- Excess over the baseline with an always blocking all-false child
pattern and every other pattern neutral. -/
@[expose] def excess (f : Mark → ℝ) (z : Mark) :=
  f (up (flip z)) + f (up z) + f (down z) - 2 * f 0

theorem Admissible.special_sum (h : Admissible S) (f : Mark → ℝ) (i : Fin d) (z : Mark) :
    ∑ s ∈ S, f (special s i z) = (S.card - (1 : ℝ)) * f 0 + excess f z := by
  have he (s : Shape d) : f (special s i z) = f 0 +
      (if s = (true, ∅) then f (up (flip z)) - f 0 else 0) +
      (if s = (true, {i}) then f (up z) - f 0 else 0) +
      (if s = (false, {i}) then f (down z) - f 0 else 0) := by
    by_cases h₁ : s = (true, ∅)
    · simp [h₁, special]
    by_cases h₂ : s = (true, {i})
    · simp [h₂, special]
    by_cases h₃ : s = (false, {i})
    · simp [h₃, special]
    simp [special, h₁, h₂, h₃]
  simp only [he, sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', ite_eq_left h.force,
    ite_eq_left (h.single _ _), excess]
  ring

theorem Admissible.effect_sum (h : Admissible S) (f : Mark → ℝ) (m : Fin d → Message) :
    ∑ s ∈ S, eval f (effect s m) = (S.card - (1 : ℝ)) * f 0 +
      ∑ i, if live m = {i} then excess f (data (m i)) else 0 := by
  by_cases he : ∃ i, live m = {i}
  · obtain ⟨i, hi⟩ := he
    simp only [effect_single hi, eval, h.special_sum, hi, singleton_inj, sum_ite_eq,
      mem_univ, ite_true]
  · have hu (s : Shape d) :
        eval f (effect s m) = f 0 - (if s = (true, ∅) then f 0 else 0) := by
      rw [effect_other he]
      split <;> simp [eval]
    have hv (i : Fin d) : live m ≠ {i} := fun hi ↦ he ⟨i, hi⟩
    simp only [hu, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', ite_eq_left h.force,
      ite_eq_right (hv _)]
    ring

end

end

end Papers.arxiv_2611_05981.TreeFlow
