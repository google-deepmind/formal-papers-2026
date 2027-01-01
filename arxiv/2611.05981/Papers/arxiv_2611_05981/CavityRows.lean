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

public import Papers.arxiv_2611_05981.HellingerUnpin

/-!
# Indexing the children of the incident clauses
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

open CoreLaw

variable {A : Type} {n N d : ℕ}

/-- Index the children in an ordered list of clauses. -/
@[expose] def rows (N d : ℕ) (A : Type) : (Fin (N * d) → A) ≃ (Fin N → Fin d → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

theorem rows_apply (x : Fin (N * d) → A) (j : Fin N) (i : Fin d) :
    rows N d A x j i = x (finProdFinEquiv (j, i)) := rfl

theorem E_rows [Fintype A] (p : Fin (N * d) → CoreLaw.Dist A)
    (f : (Fin N → Fin d → A) → ℝ) :
    E (draw p) (fun x ↦ f (rows N d A x)) =
      E (draw (fun j ↦ draw (rows N d _ p j))) f := by
  rw [E, E, ← Equiv.sum_comp (rows N d A)]
  refine sum_congr rfl fun x _ ↦ ?_
  congr 1
  change ∏ i, (p i).wt (x i) = ∏ j, ∏ i, (rows N d _ p j i).wt (rows N d A x j i)
  rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  rfl

/-- The remaining literals save a clause whose root literal fails. -/
@[expose] def saves (s : Signs d) (b : Bool) (x : Assignment d) : Prop :=
  s.1 = b → x ≠ s.2

/-- All incident clauses are satisfied with root bit `b`. -/
@[expose] def accepts (s : Fin N → Signs d) (b : Bool) (x : Assignment (N * d)) : Prop :=
  ∀ j, saves (s j) b (rows N d Bool x j)

variable {Y : Type} [Fintype Y]

theorem pr_draw (p : Fin N → CoreLaw.Dist Y) (P : Fin N → Y → Prop) :
    (draw p).pr (fun x ↦ ∀ j, P j (x j)) = ∏ j, (p j).pr (P j) := by
  classical
  simp only [← E_indicator]
  rw [← E_draw_product p (fun j y ↦ if P j y then 1 else 0)]
  refine E_congr fun x _ ↦ ?_
  rw [prod_boole]
  by_cases h : ∀ j, P j (x j) <;> simp [h]

theorem pr_saves (p : Fin d → CoreLaw.Dist Bool) (b : Bool) (s : Signs d) :
    (draw p).pr (saves s b) = factor b (fun i ↦ (p i).wt true) s := by
  classical
  by_cases he : s.1 = b
  · have h := (draw p).split (fun _ ↦ True) (fun y ↦ y = s.2)
    have heq : (draw p).pr (fun y ↦ y = s.2) = ∏ i, signed ((p i).wt true) (s.2 i) := by
      have hp (i : Fin d) : (p i).wt (s.2 i) = signed ((p i).wt true) (s.2 i) := by
        have ht := (p i).total
        rw [Fintype.sum_bool] at ht
        cases s.2 i <;> simp [signed]
        linarith
      simp [CoreLaw.Dist.pr, sum_filter, draw, hp]
    simp only [true_and, CoreLaw.Dist.all, heq] at h
    unfold saves
    simp only [factor, he, ↓reduceIte, forall_const, ne_eq]
    linarith
  · unfold saves
    simp [factor, he, CoreLaw.Dist.all]

theorem pr_rows [Fintype A] (p : Fin (N * d) → CoreLaw.Dist A)
    (P : (Fin N → Fin d → A) → Prop) :
    (draw p).pr (fun x ↦ P (rows N d A x)) =
      (draw (fun j ↦ draw (rows N d _ p j))).pr P := by
  classical
  simp only [← E_indicator]
  exact E_rows p (fun x ↦ if P x then 1 else 0)

theorem pr_accepts (p : Fin (N * d) → CoreLaw.Dist Bool) (b : Bool) (s : Fin N → Signs d) :
    (draw p).pr (accepts s b) = weight b (rows N d ℝ (fun i ↦ (p i).wt true)) s := by
  classical
  let P := fun (j : Fin N) ↦ saves (s j) b
  let F := fun x : Fin N → Assignment d ↦ ∀ j, P j (x j)
  change (draw p).pr (fun x ↦ F (rows N d Bool x)) = _
  rw [pr_rows p F, pr_draw _ P]
  exact prod_congr rfl fun j _ ↦ pr_saves _ _ _

end

end

end Papers.arxiv_2611_05981.Ordinary
