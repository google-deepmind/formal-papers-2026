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

public import Papers.arxiv_2611_05981.RepairState

/-!
# Small-set events in Lemma 7.11

All counts keep occurrence indices. The forcing and multi-true families
are disjoint. The remaining clauses, for a satisfying starting state,
are precisely the exceptional clauses of the coupled walk.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

noncomputable section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

/-- The forcing family of the retained subformula. -/
@[expose] def forcing (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) :=
  I.filter fun j ↦ (sat (F j) x).card = 1

/-- Multi-true clauses of the full formula. -/
@[expose] def multi (F : Formula n m) (x : Assignment n) :=
  univ.filter fun j ↦ 2 ≤ (sat (F j) x).card

/-- Omitted clauses with at most one true literal. -/
@[expose] def exceptional (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) :=
  univ.filter fun j ↦ j ∉ I ∧ (sat (F j) x).card ≤ 1

open scoped Classical in
/-- Clauses with no available small complete tree avoiding the set. -/
@[expose] def noTree (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n)
    (k : ℕ) (B : Finset (Fin n)) :=
  (forcing F I x ∪ multi F x).filter fun j ↦ sat (F j) x ⊆ B ∧
    ¬∃ p : Piece F I x, p.job = j ∧ p.Small k ∧ Disjoint p.tree.vars B

/-- Forcing clauses with their forced variable in the set. -/
@[expose] def forcedIn (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n)
    (B : Finset (Fin n)) := (forcing F I x).filter fun j ↦ sat (F j) x ⊆ B

/-- A link has every true literal in the set and also a false literal there. -/
@[expose] def links (F : Formula n m) (x : Assignment n) (A : Finset (Fin m))
    (B : Finset (Fin n)) :=
  A.filter fun j ↦ sat (F j) x ⊆ B ∧ ∃ v ∈ B, v ∈ (F j).vars ∧ x v ≠ (F j).sign v

/-- The three events of Lemma 7.11 for one fixed intermediate superformula. -/
structure SmallSets (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n)
    (k : ℕ) (ρ : ℝ) : Prop where
  blocked : ∀ B : Finset (Fin n), (B.card : ℝ) ≤ ρ * n →
    ((noTree F I x k B).card : ℝ) < max (ρ ^ 4 * n) (B.card / (1024 * Real.log k ^ 20))
  force : ∀ B : Finset (Fin n), ρ ^ 4 * n ≤ B.card → B.card ≤ ⌈2 * ρ * n⌉₊ →
    ((forcedIn F I x B).card : ℝ) ≤ Real.log k ^ 8 * B.card
  link : ∀ B : Finset (Fin n), ρ ^ 4 * n ≤ B.card → (B.card : ℝ) ≤ ρ * n →
    ((links F x (forcing F I x) B).card : ℝ) + 2 * (links F x (multi F x) B).card <
      (1 + 1 / (4 * Real.log k ^ 6)) * B.card

/-- Partition of the occurrences used in Lemma 7.12. -/
theorem classify (hx : Satisfies F I x) (j : Fin m) :
    j ∈ forcing F I x ∨ j ∈ multi F x ∨ j ∈ exceptional F I x := by
  simp only [forcing, multi, exceptional, mem_filter, mem_univ, true_and]
  by_cases h : j ∈ I
  · have ht := card_pos.mpr (hx j h)
    simp only [h, true_and, not_true_eq_false, false_and, or_false]
    omega
  · simp only [h, false_and, false_or, not_false_eq_true, true_and]
    omega

end

end

end Papers.arxiv_2611_05981.LocalRepair
