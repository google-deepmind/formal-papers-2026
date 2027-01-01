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

public import Papers.arxiv_2611_05981.NeighborhoodRealizes

/-!
# Ordered trees with finite sets of variable and clause labels
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Real Filter Finset TreeFlow SoftField Reveal

variable {d t r N : ℕ} {S : Finset (Shape d)}

/-- A finite rooted incidence tree, with a specified order of the child positions
and a pattern of satisfied literals on each clause. -/
structure Diagram (S : Finset (Shape d)) (t : ℕ) where
  /-- Variables. -/
  V : Type
  /-- Clause occurrences. -/
  C : Type
  [vars : Fintype V]
  [clauses : Fintype C]
  /-- Root variable. -/
  root : V
  /-- Number of variable steps from the root. -/
  level : V → ℕ
  /-- Parent of a clause. -/
  parent : C → V
  /-- The ordered child variables. -/
  child : C → Fin d → V
  /-- Which literals are true under the planting. -/
  pattern : C → ↥S
  zero : level root = 0
  depth : ∀ u, level u ≤ t
  step : ∀ j i, level (child j i) = level (parent j) + 1
  distinct : ∀ j, Function.Injective (child j)
  cover : ∀ u, u ≠ root → ∃ j i, child j i = u
  size : Fintype.card V = 1 + d * Fintype.card C

attribute [instance] Diagram.vars Diagram.clauses

/-- A leaf with no incident clause. -/
@[expose] def leaf (S : Finset (Shape d)) : Diagram S 0 where
  V := Unit
  C := Empty
  root := ()
  level _ := 0
  parent := Empty.elim
  child := Empty.elim
  pattern := Empty.elim
  zero := rfl
  depth _ := le_rfl
  step := Empty.elim
  distinct j := j.elim
  cover u h := (h (Subsingleton.elim _ _)).elim
  size := by simp

/-- Graft one diagram at every child position of the new root. -/
@[expose] def graft (s : Fin N → ↥S) (D : Fin N × Fin d → Diagram S t) :
    Diagram S (t + 1) where
  V := Unit ⊕ (Σ a, (D a).V)
  C := Fin N ⊕ (Σ a, (D a).C)
  root := .inl ()
  level := Sum.elim (fun _ ↦ 0) (fun a ↦ (D a.1).level a.2 + 1)
  parent := Sum.elim (fun _ ↦ .inl ()) (fun a ↦ .inr ⟨a.1, (D a.1).parent a.2⟩)
  child := Sum.elim (fun j i ↦ .inr ⟨(j, i), (D (j, i)).root⟩)
    (fun a i ↦ .inr ⟨a.1, (D a.1).child a.2 i⟩)
  pattern := Sum.elim s (fun a ↦ (D a.1).pattern a.2)
  zero := rfl
  depth := by
    rintro (_ | ⟨a, u⟩)
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ ((D a).depth u)
  step := by
    rintro (j | ⟨a, j⟩) i
    · exact congrArg (· + 1) (D (j, i)).zero
    · exact congrArg (· + 1) ((D a).step j i)
  distinct := by
    rintro (j | ⟨a, j⟩) i l h
    · exact congrArg Prod.snd (congrArg Sigma.fst (Sum.inr.inj h))
    · apply (D a).distinct j
      exact Sigma.mk.inj_iff.mp (Sum.inr.inj h) |>.2 |> eq_of_heq
  cover := by
    rintro (_ | ⟨a, u⟩) h
    · exact (h rfl).elim
    · by_cases hu : u = (D a).root
      · exact ⟨.inl a.1, a.2, by rw [hu]; rfl⟩
      obtain ⟨j, i, rfl⟩ := (D a).cover u hu
      exact ⟨.inr ⟨a, j⟩, i, rfl⟩
  size := by
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_unit, Fintype.card_fin,
      fun a ↦ (D a).size, sum_add_distrib, sum_const, card_univ, Fintype.card_prod,
      smul_eq_mul, mul_one, ← mul_sum]
    ring

end

end

end Papers.arxiv_2611_05981.FlowScore
