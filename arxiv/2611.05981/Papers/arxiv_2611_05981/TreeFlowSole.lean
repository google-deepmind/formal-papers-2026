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

public import Papers.arxiv_2611_05981.TreeFlowPatterns
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Independent sibling messages and the contribution of a single free child
-/

namespace Papers.arxiv_2611_05981.TreeFlow

public section

noncomputable section

open Real SoftField Finset

variable {A : Type} {d : ℕ} {p : A → ℝ} {v : A → Message} {P : Params}
  {X : MarkedLaw}

/-- Independent tuples of countable histories. The factors at the
different positions may differ. -/
theorem independent {p : Fin d → A → ℝ} {s : Fin d → ℝ}
    (h : ∀ i, HasSum (p i) (s i)) :
    HasSum (fun x : Fin d → A ↦ ∏ i, p i (x i)) (∏ i, s i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_succ, ← (Fin.consEquiv (fun _ : Fin (d + 1) ↦ A)).hasSum_iff]
    have h' := ih (p := fun i ↦ p i.succ) (s := fun i ↦ s i.succ) (fun i ↦ h _)
    refine ((h 0).mul h' (summable_mul_of_summable_norm (h 0).summable.norm
      h'.summable.norm)).congr_fun ?_
    rintro ⟨v, x⟩
    simp [Fin.consEquiv_apply, Fin.prod_univ_succ]

theorem tuples (d : ℕ) (h : HasSum p 1) :
    HasSum (fun x : Fin d → A ↦ ∏ i, p (x i)) 1 := by
  simpa using independent (p := fun _ : Fin d ↦ p) (s := fun _ ↦ 1) (fun _ ↦ h)

theorem insert_product (i : Fin d) (p : Fin d → ℝ) (b : ℝ) :
    (∏ j, if j = i then b else p j) = b * ∏ j ∈ univ.erase i, p j := by
  rw [← mul_prod_erase _ _ (mem_univ i), ite_eq_left rfl]
  exact congrArg (b * ·) (prod_congr rfl fun j hj ↦ ite_eq_right (mem_erase.mp hj).1)

/-- A marked test at position i, gated by every sibling being frozen. -/
theorem single_product (g : Mark → ℝ) (i : Fin d) (x : Fin d → A) :
    (∏ j, if j = i then p (x j) * eval g (v (x j))
      else if v (x j) = none then p (x j) else 0) =
    (∏ j, p (x j)) *
      (if live (v ∘ x) = {i} then g (data (v (x i))) else 0) := by
  rw [← mul_prod_erase _ _ (mem_univ i), ite_eq_left rfl]
  have he : (∏ j ∈ univ.erase i, if j = i then p (x j) * eval g (v (x j))
      else if v (x j) = none then p (x j) else 0) =
      ∏ j ∈ univ.erase i, if v (x j) = none then p (x j) else 0 :=
    prod_congr rfl fun j hj ↦ ite_eq_right (mem_erase.mp hj).1
  rw [he]
  simp only [live_single, Function.comp_apply]
  by_cases hs : ∀ j, j ≠ i → v (x j) = none
  · have ht := prod_ite_of_true (s := univ.erase i)
      (p := fun j ↦ v (x j) = none) (fun j hj ↦ hs j (mem_erase.mp hj).1)
      (fun j ↦ p (x j)) (fun _ ↦ (0 : ℝ))
    rw [ht, ← mul_prod_erase univ (fun j ↦ p (x j)) (mem_univ i)]
    cases v (x i) <;> simp [eval, data, and_iff_left hs, mul_right_comm]
  · have hn := hs
    push Not at hn
    obtain ⟨j, hj, hj'⟩ := hn
    rw [prod_eq_zero (mem_erase.mpr ⟨hj, mem_univ j⟩) (by simp [hj'])]
    simp [hs]

theorem Represents.single (h : Represents P p v X) {g : Mark → ℝ} {b : ℝ}
    (hg : HasSum (fun j ↦ p j * eval g (v j)) b) (i : Fin P.d) :
    HasSum (fun x : Fin P.d → A ↦ (∏ j, p (x j)) *
      (if live (v ∘ x) = {i} then g (data (v (x i))) else 0))
      (b * P.siblings X.law) := by
  let q (j : Fin P.d) (w : A) :=
    if j = i then p w * eval g (v w) else if v w = none then p w else 0
  let s (j : Fin P.d) := if j = i then b else 1 - X.law.u / P.S
  have he (j) : HasSum (q j) (s j) := by
    by_cases hj : j = i
    · simpa only [q, s, hj, ite_true] using hg
    · simpa only [q, s, ite_eq_right hj] using h.frozen
  have hprod : (∏ j, s j) = b * P.siblings X.law := by
    rw [show s = (fun j ↦ if j = i then b else 1 - X.law.u / P.S) by rfl,
      insert_product i (fun _ ↦ 1 - X.law.u / P.S), prod_const,
      card_erase_of_mem (mem_univ i), card_fin]
    rfl
  rw [← hprod]
  exact (independent he).congr_fun fun x ↦ (single_product g i x).symm

end

end

end Papers.arxiv_2611_05981.TreeFlow
