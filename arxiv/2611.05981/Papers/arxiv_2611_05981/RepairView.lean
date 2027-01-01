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

public import Papers.arxiv_2611_05981.EscapeSymmetry

/-!
# Retagging the sample at a walk endpoint

For each occurrence keep the original scope. On retained clauses transfer
the truth values at the current assignment to a fixed reference assignment.
On omitted clauses use the signs falsified by the reference assignment.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation ConnectEvents Spread Escape

variable {n k m : ℕ}

/-- Preserve the scope and write the current literal truth values relative to `a`. -/
@[expose] def retag (a z y : Assignment n) (c : RandomClause n k) : RandomClause n k :=
  ⟨c.1, if (sat (drawClause c) z).Nonempty then fun i ↦ a i ^^ (y i ^^ c.2 i)
    else forbiddenSigns c.1 a⟩

/-- The resulting multiset after retagging every occurrence, including omitted clauses. -/
@[expose] def view (a z y : Assignment n) (S : Multiset (RandomClause n k)) :=
  S.map (retag a z y)

@[simp] theorem vars_retag (a z y : Assignment n) (c : RandomClause n k) :
    (drawClause (retag a z y c)).vars = (drawClause c).vars := rfl

@[simp] theorem sat_retag (a z y : Assignment n) (c : RandomClause n k) :
    sat (drawClause (retag a z y c)) a =
      if (sat (drawClause c) z).Nonempty then sat (drawClause c) y else ∅ := by
  by_cases h : (sat (drawClause c) z).Nonempty
  · rw [ite_eq_left h]
    refine filter_congr fun i hi ↦ ?_
    change i ∈ c.1.val at hi
    simp only [retag, ite_eq_left h]
    simp only [drawClause, dite_eq_left hi]
    cases a i <;> cases y i <;> cases c.2 ⟨i, hi⟩ <;> decide
  · rw [ite_eq_right h, ← not_nonempty_iff_eq_empty]
    unfold retag
    rw [ite_eq_right h, sat_drawClause_iff]
    simp

@[simp] theorem retag_self (a : Assignment n) (c : RandomClause n k) :
    retag a a a c = c := by
  obtain ⟨s, f⟩ := c
  by_cases h : f = forbiddenSigns s a
  · subst f
    simp [retag, sat_drawClause_iff]
  · simp [retag, sat_drawClause_iff, h]

@[simp] theorem view_self (a : Assignment n) (S : Multiset (RandomClause n k)) :
    view a a a S = S := by
  have h : retag (k := k) a a a = id := funext (retag_self a)
  rw [view, h, Multiset.map_id]

theorem view_bag (a z y : Assignment n) (d : FormulaDraw n k m) :
    view a z y (bag d) = bag (fun j ↦ retag a z y (d j)) := by
  let f : Multiset (RandomClause n k) →+ Multiset (RandomClause n k) :=
    { toFun := view a z y
      map_zero' := Multiset.map_zero _
      map_add' := Multiset.map_add _ }
  change f (∑ j, {d j}) = _
  rw [map_sum]
  rfl

theorem view_shift (a b z y : Assignment n) (d : FormulaDraw n k m) :
    view a (shift b z) (shift b y) (bag (shiftDraw b d)) = view a z y (bag d) := by
  rw [view_bag, view_bag]
  apply congrArg bag
  funext j
  unfold retag
  rw [shift_sat]
  simp only [shiftDraw, shift]
  split
  · congr 1
    funext i
    cases b i <;> simp
  · rfl

private theorem retag_mask (a z y : Assignment n) (d : FormulaDraw n k m) (j : Fin m) :
    retag a z y (d j) =
      (mask d z j).elim (⟨(d j).1, forbiddenSigns (d j).1 a⟩ : RandomClause n k)
        (fun c ↦ ⟨c.1, fun i ↦ a i ^^ (y i ^^ c.2 i)⟩) := by
  unfold retag mask
  split <;> rfl

/-- A lifted step does not affect the view at any given endpoint. -/
theorem view_resign (a z y x : Assignment n) (d : FormulaDraw n k m)
    (hy : SolvesMask (mask d z) y) :
    view a y x (bag (resign d z y)) = view a z x (bag d) := by
  rw [view_bag, view_bag]
  apply congrArg bag
  funext j
  have hs : (resign d z y j).1 = (d j).1 := by
    unfold resign mask
    split <;> rfl
  rw [retag_mask, retag_mask, resign_mask d z y hy, hs]

end

end Papers.arxiv_2611_05981.LocalRepair
