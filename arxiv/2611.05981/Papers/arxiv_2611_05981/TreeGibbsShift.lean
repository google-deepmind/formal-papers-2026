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


public import Papers.arxiv_2611_05981.PoissonTree
public import Papers.arxiv_2611_05981.CavityRows

/-!
# Subtrees below the root

An address stores the newest step first, so the subtree below the child `c` of the root
consists of the addresses `a ++ [c]`. The vertices, boundary and clauses of a tree of depth
`r + 1` split into the root part and the depth-`r` trees below the children.
-/

namespace Papers.arxiv_2611_05981.TreeGibbs

public section

noncomputable section

open Finset PoissonTree

variable {d : ℕ} {X M : Type}

/-- Labels of the subtree below the child `c` of the root. -/
@[expose] def shift (c : ℕ × Fin d) (t : Node d → X) : Node d → X := fun a ↦ t (a ++ [c])

theorem generation_shift (ω : Sample d M) (c : ℕ × Fin d) (r : ℕ) (a : Node d) :
    a ++ [c] ∈ generation ω (r + 1) ↔ c.1 < (ω []).1 ∧ a ∈ generation (shift c ω) r := by
  induction r generalizing a with
  | zero =>
    rcases a with _ | ⟨⟨j, i⟩, a⟩
    · obtain ⟨j, i⟩ := c
      simp only [List.nil_append, zero_add]
      rw [mem_generation]
      simp [generation]
    · rw [List.cons_append, mem_generation]
      simp [generation]
  | succ r ih =>
    rcases a with _ | ⟨⟨j, i⟩, a⟩
    · obtain ⟨j, i⟩ := c
      rw [List.nil_append, mem_generation]
      constructor
      · exact fun h ↦ by simpa using generation_depth h.1
      · exact fun h ↦ by simpa using generation_depth h.2
    · rw [List.cons_append, mem_generation, mem_generation, ih, and_assoc]
      rfl

theorem generation_nil (ω : Sample d M) (r : ℕ) : [] ∉ generation ω (r + 1) :=
  fun h ↦ by simpa using generation_depth h

theorem ball_shift (ω : Sample d M) (c : ℕ × Fin d) (r : ℕ) (a : Node d) :
    a ++ [c] ∈ ball ω (r + 1) ↔ c.1 < (ω []).1 ∧ a ∈ ball (shift c ω) r := by
  rw [mem_ball, mem_ball, List.length_append, List.length_singleton, generation_shift,
    and_assoc, Nat.add_le_add_iff_right]

theorem clauses_shift (ω : Sample d M) (c : ℕ × Fin d) (r : ℕ) (a : Node d) (j : ℕ) :
    (a ++ [c], j) ∈ clauses ω (r + 1) ↔
      c.1 < (ω []).1 ∧ (a, j) ∈ clauses (shift c ω) r := by
  rw [mem_clauses, mem_clauses, List.length_append, List.length_singleton, ball_shift,
    and_assoc, Nat.add_lt_add_iff_right]
  rfl

theorem clauses_nil (ω : Sample d M) (r j : ℕ) :
    ([], j) ∈ clauses ω (r + 1) ↔ j < (ω []).1 := by
  rw [mem_clauses, mem_ball]
  simp [show [] ∈ generation ω 0 from mem_singleton_self _]

theorem scope_shift (a : Node d) (c : ℕ × Fin d) (j : ℕ) (i : Fin (d + 1)) :
    scope (a ++ [c]) j i = scope a j i ++ [c] := by
  cases i using Fin.cases <;> simp [scope]

/-- Name of the child with index `i` in a root star of `N` clauses. -/
@[expose] def slot {N : ℕ} (i : Fin (N * d)) : ℕ × Fin d :=
  ((finProdFinEquiv.symm i).1.val, (finProdFinEquiv.symm i).2)

theorem slot_injective {N : ℕ} : Function.Injective (slot (d := d) (N := N)) := by
  intro i i' h
  have h1 : (finProdFinEquiv.symm i).1.val = (finProdFinEquiv.symm i').1.val :=
    congrArg Prod.fst h
  have h2 : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm i').2 :=
    (Prod.ext_iff.mp h).2
  exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext h1) h2)

theorem slot_lt {N : ℕ} (i : Fin (N * d)) : (slot i).1 < N := (finProdFinEquiv.symm i).1.isLt

theorem slot_pair {N : ℕ} (j : Fin N) (i : Fin d) :
    slot (finProdFinEquiv (j, i)) = (j.val, i) := by simp [slot]

theorem slot_surjective {N : ℕ} {c : ℕ × Fin d} (h : c.1 < N) :
    ∃ i : Fin (N * d), slot i = c :=
  ⟨finProdFinEquiv (⟨c.1, h⟩, c.2), slot_pair _ _⟩

end

end

end Papers.arxiv_2611_05981.TreeGibbs
