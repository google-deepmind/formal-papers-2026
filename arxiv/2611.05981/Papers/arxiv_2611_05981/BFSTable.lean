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

public import Papers.arxiv_2611_05981.BFSRead
public import Mathlib.Data.Finset.Sort

/-!
# Reverse incidence lists assembled by scattering once per edge
-/

namespace Papers.arxiv_2611_05981.RepairBFS

public section

section

open Finset RepairAugment

variable {A B : Type*} [LinearOrder B]
  {E : A → Finset B} {f : A → B} {U : Finset B} {I R : Finset A} {a b c : A}
  {p q : List (B ×ₗ A)} {l r s : List A} {L : List (List A)} {d t : ℕ}
  {v : B} {w : List B}

/-- Push a copy number into the variable rows listed in w. Each update
only replaces a row head, leaving a link to the previous head. -/
@[expose] def scatter (a : A) (w : List B) (g : B → List A) :=
  w.foldl (fun h v ↦ Function.update h v (a :: h v)) g

/-- Visit each copy once, populating the reverse adjacency table. -/
@[expose] def table (E : A → Finset B) : List A → B → List A
  | [] => fun _ ↦ []
  | a :: l => scatter a (E a).sort (table E l)

theorem scatter_get (a : A) (hw : w.Nodup) (g : B → List A) (v : B) :
    scatter a w g v = if v ∈ w then a :: g v else g v := by
  induction w generalizing g with
  | nil => simp [scatter]
  | cons u w ih =>
    rw [scatter, List.foldl_cons]
    change scatter a w (Function.update g u (a :: g u)) v = _
    rw [ih (List.nodup_cons.mp hw).2]
    by_cases he : v = u
    · subst v
      simp [hw.notMem]
    · simp [he]

theorem table_get (E : A → Finset B) (l : List A) (v : B) :
    table E l v = l.filter fun a ↦ decide (v ∈ E a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [table, scatter_get _ (sort_nodup _ _), ih]
    by_cases hv : v ∈ E a <;> simp [hv]

theorem mem_table : a ∈ table E l v ↔ a ∈ l ∧ v ∈ E a := by
  simp [table_get]

theorem sum_table [Fintype B] (E : A → Finset B) (l : List A) :
    ∑ v, (table E l v).length = (l.map fun a ↦ (E a).card).sum := by
  induction l with
  | nil => simp [table]
  | cons a l ih =>
    have he (v : B) :
        (table E (a :: l) v).length = (if v ∈ E a then 1 else 0) + (table E l v).length := by
      rw [table, scatter_get _ (sort_nodup _ _)]
      by_cases hv : v ∈ E a <;> simp [hv, Nat.add_comm]
    simp only [he, sum_add_distrib, ih, List.map_cons, List.sum_cons, sum_boole]
    simp

theorem table_le [Fintype B] (hw : ∀ a, (E a).card ≤ d) (l : List A) :
    ∑ v, (table E l v).length ≤ l.length * d := by
  rw [sum_table]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ d]
    exact Nat.add_le_add (hw a) ih

end

end

end Papers.arxiv_2611_05981.RepairBFS
