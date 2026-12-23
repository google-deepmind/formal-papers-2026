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

public import Papers.arxiv_2611_05981.RAMGrow

/-!
# Uniform bounds for the entire search below one root
-/

namespace Papers.arxiv_2611_05981.RepairRAM

public section

section

open Finset LocalRepair

variable {n m k b : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}

/-- Include copying the result into the parent. -/
@[expose] def work {α : Type} (z : List α × ℕ) := z.2 + 4 * (z.1.length + 1)

theorem join_length {α β : Type} (l : List α) (f : α → List β × ℕ) :
    4 * (join l f).1.length ≤ (join l f).2 := by
  induction l with
  | nil => simp [join]
  | cons a l ih =>
    simp only [join, List.map_cons, List.flatMap_cons, List.length_append, List.sum_cons] at *
    omega

theorem join_bound {α β : Type} (l : List α) (f : α → List β × ℕ) (B : ℕ)
    (h : ∀ a, work (f a) ≤ B) : (join l f).2 ≤ l.length * B := by
  induction l with
  | nil => simp [join]
  | cons a l ih =>
    rw [List.length_cons, Nat.succ_mul, add_comm]
    exact Nat.add_le_add (h _) ih

/-- Word operations per input entry for a node with at most `b` variables
and at most `b` occurrences, including space for the leaf. -/
@[expose] def node (k b : ℕ) := 64 * (b + b + k + 2) ^ 3 + 8

/-- Bound for an entire branch, summing over all fresh children. -/
@[expose] def branch (k b : ℕ) : ℕ → ℕ
  | 0 => node k b
  | r + 1 => node k b + 2 * (k * branch k b r)

theorem inspect_le {t : TreeCode n m} (hv : t.vars.card ≤ b) (hc : t.clauses.card ≤ b)
    (k : ℕ) : inspect k t + 8 ≤ node k b * (n + m + 1) := by
  rw [node, add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64
    (Nat.pow_le_pow_left (by omega) _))) (by omega)

theorem expand_le (hw : ∀ j, (F j).vars.card ≤ k) (r : ℕ) (t : TreeCode n m)
    (hv : t.vars.card + r ≤ b) (hc : t.clauses.card + r ≤ b) :
    work (expand F I x k r t) ≤ branch k b r * (n + m + 1) := by
  induction r generalizing t with
  | zero =>
    rw [branch, expand]
    refine le_trans ?_ (inspect_le hv hc k)
    split <;> simp [work]
  | succ r ih =>
    have ht := inspect_le (t := t) (b := b) (by omega) (by omega) k
    rw [branch, expand, add_mul, mul_assoc 2, mul_assoc k]
    split
    next h =>
      let a := ofLex ((TreeCode.todo F I x t).min' h)
      let l := ((F a.2).vars \ t.vars).sort
      let f := fun u ↦ expand F I x k r (t.attach a.1 a.2 u)
      have hl : l.length ≤ k := by
        unfold l
        rw [length_sort]
        exact (card_le_card sdiff_subset).trans (hw _)
      have hj := join_bound l f (branch k b r * (n + m + 1)) fun u ↦
        ih (t.attach a.1 a.2 u)
          (by simp only [TreeCode.attach]; have := card_insert_le u t.vars; omega)
          (by simp only [TreeCode.attach]; have := card_insert_le a.2 t.clauses; omega)
      have hu := hj.trans (Nat.mul_le_mul_right _ hl)
      have hh := join_length l f
      change inspect k t + (join l f).2 + 4 * ((join l f).1.length + 1) ≤ _
      omega
    · exact le_trans (by simpa [work] using ht) (Nat.le_add_right _ _)

/-- Worst-case multiplier for searching all the roots of one clause. -/
@[expose] def searchFactor (k b : ℕ) :=
  8 * (k + 1) ^ 2 + k * branch k (b + 1) (b - 1)

theorem select_le (hw : ∀ j, (F j).vars.card ≤ k) (s : State F I x) (b : ℕ) (j : Fin m) :
    (select s k b j).2 ≤ searchFactor k b * (n + m + 1) := by
  have h := join_bound (F j).vars.sort
    (fun v ↦ expand F I x k (b - 1) (TreeCode.seed m v))
    (branch k (b + 1) (b - 1) * (n + m + 1))
    fun v ↦ expand_le hw _ _
      (by simp only [TreeCode.seed, card_singleton]; omega)
      (by simp only [TreeCode.seed, card_empty]; omega)
  rw [length_sort] at h
  rw [searchFactor, add_mul, mul_assoc k]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
    (h.trans (Nat.mul_le_mul_right _ (hw j)))

end

end

end Papers.arxiv_2611_05981.RepairRAM
