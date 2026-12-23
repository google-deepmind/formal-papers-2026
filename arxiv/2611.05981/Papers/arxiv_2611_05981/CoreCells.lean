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

public import Papers.arxiv_2611_05981.CoreRecursion

/-!
# Joint law of the core and singly forced vertices
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

variable {n : ℕ} {A : Type} {U V B : Finset (Fin n)} {v : Fin n}
  {D E : Rule n A} {r t : Fin n → A}
  {H : Finset (Fin n)}

theorem single_sub (D : Rule n A) (r : Fin n → A) : single D r ⊆ core D r :=
  filter_subset _ _

/-- The event of a given core with a specified set of degree-one rows. -/
@[expose] def Cell (D : Rule n A) (U H : Finset (Fin n)) (r : Fin n → A) :=
  core D r = U ∧ single D r = H

theorem Cell.sub (h : Cell D U H r) : H ⊆ U := by
  rw [← h.1, ← h.2]
  exact single_sub _ _

variable [Fintype A] {p q : Fin n → Dist A}

theorem cell_pr (p : Fin n → Dist A) (D : Rule n A) (hh : H ⊆ U) :
    (draw p).pr (Cell D U H) =
      barrier p D U * ∏ i ∈ U, (p i).pr (fun a ↦ category H i (D.count U i a)) := by
  rw [(draw p).congr (P := Cell D U H) (fun _ ↦ cell hh)]
  exact factor p (outside D U) (fun i a ↦ category H i (D.count U i a)) (Subset.refl _)

theorem Same.cell_eq (h : Same p D q E) (U H : Finset (Fin n)) :
    (draw p).pr (Cell D U H) = (draw q).pr (Cell E U H) := by
  by_cases hh : H ⊆ U
  · rw [cell_pr p D hh, cell_pr q E hh, h.barrier_eq]
    exact congrArg _ (prod_congr rfl fun i hi ↦ h U i hi (category H i))
  · exact ((draw p).zero (fun _ he ↦ hh he.sub)).trans
      ((draw q).zero (fun _ he ↦ hh he.sub)).symm

theorem cells (p : Fin n → Dist A) (D : Rule n A) (P : (Fin n → A) → Prop) :
    (draw p).pr P =
      ∑ U : Finset (Fin n), ∑ H : Finset (Fin n),
        (draw p).pr (fun r ↦ P r ∧ Cell D U H r) := by
  rw [(draw p).partition P (core D)]
  refine sum_congr rfl fun U _ ↦ ?_
  rw [(draw p).partition _ (single D)]
  exact sum_congr rfl fun H _ ↦ (draw p).congr fun r ↦ and_assoc

theorem cells_sum (p : Fin n → Dist A) (D : Rule n A) :
    ∑ U : Finset (Fin n), ∑ H : Finset (Fin n), (draw p).pr (Cell D U H) = 1 := by
  simpa only [Dist.all, true_and] using (cells p D (fun _ ↦ True)).symm

theorem Same.compare (h : Same p D q E) (P : Finset (Fin n) → Finset (Fin n) → Prop) :
    (draw p).pr (fun r ↦ P (core D r) (single D r)) =
      (draw q).pr (fun r ↦ P (core E r) (single E r)) := by
  rw [cells p D, cells q E]
  refine sum_congr rfl fun U _ ↦ sum_congr rfl fun H _ ↦ ?_
  have hc (G : Rule n A) (r : Fin n → A) (he : Cell G U H r) :
      P (core G r) (single G r) ↔ P U H := by rw [he.1, he.2]
  by_cases hp : P U H
  · exact ((draw p).congr fun r ↦ and_iff_right_of_imp fun he ↦ (hc D r he).mpr hp).trans
      ((h.cell_eq U H).trans ((draw q).congr fun r ↦
        (and_iff_right_of_imp fun he ↦ (hc E r he).mpr hp).symm))
  · rw [Dist.zero (fun r he ↦ hp ((hc D r he.2).mp he.1)),
      Dist.zero (fun r he ↦ hp ((hc E r he.2).mp he.1))]

end

end

end Papers.arxiv_2611_05981.CoreLaw
