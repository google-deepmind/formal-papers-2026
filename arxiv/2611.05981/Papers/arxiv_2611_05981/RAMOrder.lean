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

public import Papers.arxiv_2611_05981.RAMBucket

/-!
# Matching the occurrence permutation with stable digit passes
-/

namespace Papers.arxiv_2611_05981.RepairRAM

public section

section

open Finset LocalRepair

variable {n m k b : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}

/-- Sorted variables of the occurrence. -/
@[expose] def scope (F : Formula n m) (j : Fin m) := (F j).vars.sort

/-- Truth values for the literals in scope order. -/
@[expose] def truth (F : Formula n m) (x : Assignment n) (j : Fin m) :=
  (scope F j).map fun v ↦ decide (x v = (F j).sign v)

/-- Start from the index list and process the three components from
least to most significant. The input index is the last tie breaker. -/
@[expose] def arrange (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) (k : ℕ) :=
  let l := pass [false, true] (fun j ↦ decide (j ∈ I)) (List.finRange m)
  let p := radix [false, true] k (truth F x) l
  radix (List.finRange n) k (scope F) p

theorem bits_sorted : [false, true].Pairwise (· < ·) := by decide

theorem mem_bits (b : Bool) : b ∈ [false, true] := by cases b <;> simp

theorem arrange_perm (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) (k : ℕ) :
    (arrange F I x k).Perm (List.finRange m) := by
  have h := pass_perm bits_sorted (fun j ↦ decide (j ∈ I)) (fun _ ↦ mem_bits _)
    (List.nodup_finRange m)
  have g := radix_perm bits_sorted mem_bits k (truth F x) (h.nodup_iff.mpr
    (List.nodup_finRange _))
  exact (radix_perm (List.pairwise_lt_finRange n) List.mem_finRange k (scope F)
    (g.nodup_iff.mpr (h.nodup_iff.mpr (List.nodup_finRange _)))).trans (g.trans h)

theorem arrange_sorted (hw : ∀ j, (F j).vars.card ≤ k) (I : Finset (Fin m)) (x : Assignment n) :
    (arrange F I x k).Pairwise (fun a b ↦ orderKey F I x a ≤ orderKey F I x b) := by
  have h := pass_sorted bits_sorted (fun j ↦ decide (j ∈ I))
    ((List.pairwise_lt_finRange m).imp le_of_lt)
  have g := radix_sorted bits_sorted k (truth F x) (fun j ↦ by
    simpa [truth, scope] using hw j) h
  have u := radix_sorted (List.pairwise_lt_finRange n) k (scope F) (fun j ↦ by
    simpa [scope] using hw j) g
  apply u.imp
  intro a b ha
  simp only [orderKey, clauseKey, Prod.Lex.le_iff, Prod.Lex.lt_iff, ofLex_toLex,
    Prod.mk.injEq, Equiv.apply_eq_iff_eq, before, truth, scope] at *
  tauto

theorem arrange_eq (hw : ∀ j, (F j).vars.card ≤ k) (I : Finset (Fin m)) (x : Assignment n) :
    arrange F I x k = orderList F I x := by
  have hp : (arrange F I x k).Perm (orderList F I x) :=
    (arrange_perm _ _ _ _).trans (List.mergeSort_perm _ _).symm
  refine hp.eq_of_pairwise ?_ (arrange_sorted hw I x) ?_
  · intro a b _ _ ha hb
    exact congrArg (fun v ↦ (ofLex v).2) (le_antisymm ha hb)
  · unfold orderList
    apply List.Pairwise.imp (fun h ↦ of_decide_eq_true h)
    exact List.pairwise_mergeSort (le := fun a b ↦ decide (orderKey F I x a ≤ orderKey F I x b))
      (fun _ _ _ hab hbc ↦ decide_eq_true <|
        le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
      (fun _ _ ↦ by simp [le_total]) _

end

end

end Papers.arxiv_2611_05981.RepairRAM
