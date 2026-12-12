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

public import Papers.arxiv_2611_05981.RepairGrow

/-!
# Bounding the search for bounded complete trees
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

variable (F I x)

/-- Count every partial tree once, together with every pair inspected in its
test for outstanding forcing clauses. This includes failed branches. -/
@[expose] def branchWork : ℕ → TreeCode n m → ℕ
  | 0, t => 1 + t.vars.card * (I \ t.clauses).card
  | a + 1, t =>
    let here := 1 + t.vars.card * (I \ t.clauses).card
    if h : (TreeCode.todo F I x t).Nonempty then
      let p := ofLex ((TreeCode.todo F I x t).min' h)
      here + ∑ u ∈ (F p.2).vars \ t.vars, branchWork a (t.attach p.1 p.2 u)
    else here

/-- Charge all roots, regardless of whether a candidate is found. -/
@[expose] def growthWork (b : ℕ) (j : Fin m) :=
  ∑ v ∈ (F j).vars, branchWork F I x (b - 1) (TreeCode.seed m v)

variable {F I x}

theorem growFrom_card (a : ℕ) (t : TreeCode n m) :
    (growFrom F I x a t).card ≤ branchWork F I x a t := by
  induction a generalizing t with
  | zero =>
    rw [growFrom, branchWork]
    split <;> simp
  | succ a ih =>
    rw [growFrom, branchWork]
    dsimp only
    split
    · exact card_biUnion_le.trans ((sum_le_sum fun u _ ↦ ih _).trans (Nat.le_add_left _ _))
    · simp

theorem grown_card (s : State F I x) (b : ℕ) (j : Fin m) :
    (grown s b j).card ≤ growthWork F I x b j := by
  unfold grown growthWork
  exact (card_filter_le _ _).trans (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ growFrom_card _ _))

/-- The budget limits both the depth and the number of parents scanned
per partial tree. Each obligation has at most `k` child choices. -/
theorem branchWork_le (hw : ∀ j, (F j).vars.card ≤ k) {b : ℕ}
    (a : ℕ) (t : TreeCode n m) (ht : t.vars.card + a ≤ b) :
    branchWork F I x a t ≤ (k + 1) ^ a * (1 + b * m) := by
  induction a generalizing t with
  | zero =>
    rw [branchWork, pow_zero, one_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul ht
      ((card_le_univ _).trans (card_fin m).le)) _
  | succ a ih =>
    have hs : 1 + t.vars.card * (I \ t.clauses).card ≤ (k + 1) ^ a * (1 + b * m) := by
      refine le_trans ?_ (Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos k) a))
      exact Nat.add_le_add_left (Nat.mul_le_mul (by omega)
        ((card_le_univ _).trans (card_fin m).le)) _
    rw [branchWork, pow_succ', Nat.succ_mul, add_mul, add_comm (_ * _ * _), mul_assoc]
    dsimp only
    split
    · next h =>
      let p := ofLex ((TreeCode.todo F I x t).min' h)
      refine Nat.add_le_add hs ?_
      refine le_trans (sum_le_sum (g := fun _ ↦ (k + 1) ^ a * (1 + b * m)) ?_) ?_
      · intro u hu
        apply ih
        change (insert u t.vars).card + a ≤ b
        have := card_insert_le u t.vars
        omega
      · rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans (hw p.2))
    · exact le_trans hs (Nat.le_add_right _ _)

/-- For fixed width and search budget, even rescanning the subformula
from scratch at every visited node costs linearly many pair inspections. -/
theorem growthWork_le (hw : ∀ j, (F j).vars.card ≤ k) (b : ℕ) (j : Fin m) :
    growthWork F I x b j ≤ k * ((k + 1) ^ (b - 1) * (1 + (b + 1) * m)) := by
  unfold growthWork
  refine le_trans (sum_le_sum (g := fun _ ↦
    (k + 1) ^ (b - 1) * (1 + (b + 1) * m)) ?_) ?_
  · intro v _
    apply branchWork_le hw
    simp only [TreeCode.seed, card_singleton]
    omega
  · rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hw j)

/-- Candidate count before any validity tests. The bound does not depend on
the number of variables or clauses. -/
theorem growFrom_width (hw : ∀ j, (F j).vars.card ≤ k) (a : ℕ) (t : TreeCode n m) :
    (growFrom F I x a t).card ≤ (k + 1) ^ a := by
  induction a generalizing t with
  | zero =>
    rw [growFrom]
    split <;> simp
  | succ a ih =>
    rw [growFrom]
    split
    · next h =>
      let p := ofLex ((TreeCode.todo F I x t).min' h)
      dsimp only
      refine card_biUnion_le.trans ((sum_le_sum fun _ _ ↦ ih _).trans ?_)
      rw [sum_const, smul_eq_mul, pow_succ']
      exact Nat.mul_le_mul_right _
        ((card_le_card sdiff_subset).trans ((hw p.2).trans (Nat.le_succ _)))
    · rw [card_singleton]
      exact Nat.one_le_pow _ _ (by omega)

theorem grown_width (hw : ∀ j, (F j).vars.card ≤ k) (s : State F I x) (b : ℕ) (j : Fin m) :
    (grown s b j).card ≤ k * (k + 1) ^ (b - 1) := by
  unfold grown
  refine (card_filter_le _ _).trans (card_biUnion_le.trans
    ((sum_le_sum fun _ _ ↦ growFrom_width hw _ _).trans ?_))
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hw j)

end

end

end Papers.arxiv_2611_05981.LocalRepair
