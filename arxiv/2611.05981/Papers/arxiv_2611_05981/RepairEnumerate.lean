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

public import Papers.arxiv_2611_05981.PoissonComparison
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.OfFn
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Executable enumeration of a multiset of signed clauses

Sorting the scopes and complete sign vectors gives a reproducible list
with exactly the original multiplicities. The separate ordering step of
Algorithm 3 then uses the assignment and the subformula mask.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation

variable {n k : ℕ}

/-- A clause is determined by its scope and its polarity at every variable,
padding with false off the scope. -/
@[expose] def signedKey (c : RandomClause n k) : List (Fin n) ×ₗ List Bool :=
  toLex ((drawClause c).vars.sort, List.ofFn (drawClause c).sign)

theorem signedKey_injective : Function.Injective (signedKey (n := n) (k := k)) := by
  rintro ⟨s, a⟩ ⟨t, b⟩ h
  have hv : s.val.sort = t.val.sort := congrArg (fun z ↦ (ofLex z).1) h
  have he : s = t := Subtype.ext (by simpa using congrArg List.toFinset hv)
  subst t
  have hs : (drawClause (k := k) ⟨s, a⟩).sign = (drawClause (k := k) ⟨s, b⟩).sign :=
    List.ofFn_injective (congrArg (fun z ↦ (ofLex z).2) h)
  have hab : a = b := by
    funext i
    simpa [drawClause, i.property] using congrFun hs i.val
  rw [hab]

/-- Enumerate all occurrences by increasing variable and sign lists. -/
@[expose] def canonicalList (S : Multiset (RandomClause n k)) : List (RandomClause n k) :=
  letI := LinearOrder.lift' signedKey (signedKey_injective (n := n) (k := k))
  S.sort

theorem canonicalList_eq (S : Multiset (RandomClause n k)) :
    (canonicalList S : Multiset _) = S := by
  let := LinearOrder.lift' signedKey (signedKey_injective (n := n) (k := k))
  exact Multiset.sort_eq S _

theorem canonicalList_sorted (S : Multiset (RandomClause n k)) :
    (canonicalList S).Pairwise (fun a b ↦ signedKey a ≤ signedKey b) := by
  let := LinearOrder.lift' signedKey (signedKey_injective (n := n) (k := k))
  exact Multiset.pairwise_sort S (· ≤ ·)

/-- Indexing the canonical enumeration retains every occurrence, including repeats. -/
theorem bag_canonical (S : Multiset (RandomClause n k)) : bag (canonicalList S).get = S := by
  have he (L : List (RandomClause n k)) : bag L.get = (L : Multiset _) := by
    induction L with
    | nil => simp [bag]
    | cons a L ih =>
      unfold bag
      refine (Fin.sum_univ_succ (n := L.length) (fun i ↦ ({(a :: L).get i} :
        Multiset (RandomClause n k)))).trans ?_
      change {a} + bag L.get = _
      rw [ih]
      simp
  exact (he _).trans (canonicalList_eq S)

end

end Papers.arxiv_2611_05981.LocalRepair
