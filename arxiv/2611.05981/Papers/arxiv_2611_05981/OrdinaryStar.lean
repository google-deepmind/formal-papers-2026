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

public import Papers.arxiv_2611_05981.OrdinaryDrift
public import Papers.arxiv_2611_05981.CavityWeight

/-!
# Random stars with independent root and child literals
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {A B : Type} [Fintype A] [Fintype B] {N d : ℕ}

/-- Ordered literal choices at a single incident clause. -/
@[expose] def literals (d : ℕ) := pair fair (iid fair d)

/-- Data in a clause of the star, keeping a sign with each child. -/
abbrev Row (A : Type) (d : ℕ) := (Fin d → A × Bool) × Bool

/-- The independent child data and sign of the root literal. -/
@[expose] def row (μ : CoreLaw.Dist A) (d : ℕ) := pair (iid (pair μ fair) d) fair

/-- Gather the child data before applying literal signs. -/
@[expose] def values (x : Fin N → Row A d) (j : Fin N) (i : Fin d) := ((x j).1 i).1

/-- Gather all literal signs. -/
@[expose] def labels (x : Fin N → Row A d) (j : Fin N) : Signs d :=
  ((x j).2, fun i ↦ ((x j).1 i).2)

/-- Evaluate a star starting with one scalar at each child. -/
@[expose] def array (p : A → ℝ) (x : Fin N → Row A d) (j : Fin N) (i : Fin d) :=
  p (values x j i)

/-- Reorder the choices to separate the child data from the literal signs. -/
@[expose] def arrange (A : Type) (d : ℕ) : ((Fin d → A) × Signs d) ≃ Row A d where
  toFun z := (fun i ↦ (z.1 i, z.2.2 i), z.2.1)
  invFun z := (fun i ↦ (z.1 i).1, z.2, fun i ↦ (z.1 i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem E_iid_equiv (μ : CoreLaw.Dist A) (ν : CoreLaw.Dist B) (e : A ≃ B)
    (h : ∀ a, ν.wt (e a) = μ.wt a) (f : (Fin N → B) → ℝ) :
    E (iid ν N) f = E (iid μ N) (fun x ↦ f (e ∘ x)) := by
  rw [E, E, ← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin N)) e)]
  refine sum_congr rfl fun x _ ↦ ?_
  change (∏ i, ν.wt (e (x i))) * f (e ∘ x) = _
  simp only [h]
  rfl

theorem arrange_wt (μ : CoreLaw.Dist A) (z : (Fin d → A) × Signs d) :
    (row μ d).wt (arrange A d z) = (pair (iid μ d) (literals d)).wt z := by
  simp only [row, iid, CoreLaw.draw, pair, arrange, Equiv.coe_fn_mk, literals, prod_mul_distrib]
  ring

theorem E_star (μ : CoreLaw.Dist A)
    (f : (Fin N → Fin d → A) → (Fin N → Signs d) → ℝ) :
    E (iid (row μ d) N) (fun x ↦ f (values x) (labels x)) =
      E (iid (iid μ d) N) (fun x ↦ E (iid (literals d) N) (f x)) := by
  rw [E_iid_equiv _ _ (arrange A d) (arrange_wt μ), E_iid_pair]
  rfl

theorem E_star_flat (μ : CoreLaw.Dist A)
    (f : (Fin N → Fin d → A) → (Fin N → Signs d) → ℝ) :
    E (iid (row μ d) N) (fun x ↦ f (values x) (labels x)) =
      E (iid μ (N * d)) (fun x ↦ E (iid (literals d) N) (f (rows N d A x))) := by
  rw [E_star]
  exact (E_rows (fun _ ↦ μ) (fun x ↦ E (iid (literals d) N) (f x))).symm

end

end

end Papers.arxiv_2611_05981.Ordinary
