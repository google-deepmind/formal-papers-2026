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

public import Papers.arxiv_2611_05981.Basic
public import Mathlib.Data.Tree.Basic

/-!
# Binary trees, unary integers and structural comparison
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

/-- Finite, self-delimiting data. A node stores two smaller values. -/
abbrev Word := BinaryTree Unit

namespace Word

/-- Branch with two children and no additional data. -/
@[match_pattern] abbrev pair (x y : Word) : Word := .node () x y

/-- Empty branch. -/
@[match_pattern] abbrev nil : Word := BinaryTree.nil

theorem pair.injEq (a b c d : Word) : pair a b = pair c d ↔ a = c ∧ b = d := by
  simp [pair]

/-- Number of tags in the unshared representation (also its length in bits). -/
@[expose] def size : Word → ℕ
  | nil => 1
  | pair x y => x.size + y.size + 1

/-- Structural order of the two constructor tags followed by their fields. -/
@[expose] def less : Word → Word → Bool
  | nil, nil => false
  | nil, pair _ _ => true
  | pair _ _, nil => false
  | pair a b, pair c d => less a c || (decide (a = c) && less b d)

theorem irrel (a : Word) : less a a ≠ true := by
  induction a <;> simp_all [less]

theorem three (a b : Word) : less a b ∨ a = b ∨ less b a := by
  induction a generalizing b with
  | nil => cases b <;> simp [less]
  | node _ x y ihx ihy =>
    cases b with
    | nil => simp [less]
    | node _ v w =>
      simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        BinaryTree.node.injEq, true_and]
      rcases ihx v with h | rfl | h
      · exact .inl (.inl h)
      · rcases ihy w with h | rfl | h
        · exact .inl (.inr ⟨rfl, h⟩)
        · exact .inr (.inl ⟨rfl, rfl⟩)
        · exact .inr (.inr (.inr ⟨rfl, h⟩))
      · exact .inr (.inr (.inl h))

theorem chain (a b c : Word) (hab : less a b) (hbc : less b c) : less a c := by
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> simp_all [less]
  | node _ x y ihx ihy =>
    cases b with
    | nil => simp [less] at hab
    | node _ u v =>
      cases c with
      | nil => simp [less] at hbc
      | node _ p q =>
        simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
        rcases hab with h | ⟨rfl, h⟩ <;> rcases hbc with g | ⟨rfl, g⟩
        · exact .inl (ihx _ _ h g)
        · exact .inl h
        · exact .inl g
        · exact .inr ⟨rfl, ihy _ _ h g⟩

instance : IsStrictTotalOrder Word (fun x y ↦ less x y = true) where
  irrefl := irrel
  trans := chain
  trichotomous := fun a b h g ↦ ((three a b).resolve_left h).resolve_right g

instance : LinearOrder Word := linearOrderOfSTO (fun x y ↦ less x y = true)

theorem pair_lt {a b c d : Word} : pair a b < pair c d ↔ a < c ∨ a = c ∧ b < d := by
  change less (pair a b) (pair c d) = true ↔ less a c = true ∨ a = c ∧ less b d = true
  simp [less]

theorem nil_lt (x y : Word) : nil < pair x y := by
  change less nil (pair x y) = true
  rfl

end Word

end

end

end Papers.arxiv_2611_05981.Time
