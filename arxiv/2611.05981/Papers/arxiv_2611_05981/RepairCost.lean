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

public import Papers.arxiv_2611_05981.RepairAlgorithm
public import Papers.arxiv_2611_05981.RepairGrowCost
public import Papers.arxiv_2611_05981.RepairMatchCost
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Polynomial scan bounds for the repair loop
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

/-- Execute the same sorted repair while counting pending-clause inspections,
tree-search nodes and forcing tests, and alternating-path table scans.
The count excludes set operations, sorting, validity checks on completed
candidates and path comparisons. -/
@[expose] def measuredRepair (b : ℕ) (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n)
    (W : Finset (Fin n)) : Option (Finset (Fin n) × Assignment n) × ℕ :=
  let e := reindex F I x
  let G := F ∘ e
  let J := reorder e I
  let r := measuredLoop (search b) (fun _ j ↦ growthWork G J x b j) matchingWork
    (n + n / 2 + 1) (initial G J x W)
  (r.1.map fun s ↦ (s.U, target s), r.2)

/-- Instrumentation preserves the result including failure. -/
theorem measuredRepair_eq (b : ℕ) :
    (measuredRepair b F I x W).1 = repair b F I x W := by
  simp only [measuredRepair, measuredLoop_result, repair, run]

/-- Uniform scan budget. The search limit depends only on the clause width. -/
@[expose] def scanBudget (k b n m : ℕ) :=
  (n + n / 2 + 1) * (m + k * ((k + 1) ^ (b - 1) * (1 + (b + 1) * m)) +
    2 * tableBudget m k)

theorem measuredRepair_le (hw : ∀ j, (F j).vars.card ≤ k) (b : ℕ) :
    (measuredRepair b F I x W).2 ≤ scanBudget k b n m := by
  let e := reindex F I x
  have hg : ∀ j, ((F ∘ e) j).vars.card ≤ k := fun j ↦ hw (e j)
  exact measuredLoop_bound (search b)
    (tree := fun _ j ↦ growthWork (F ∘ e) (reorder e I) x b j)
    (pair := matchingWork) (fun _ j ↦ growthWork_le hg b j) (matchingWork_le hg)
    (n + n / 2 + 1) (initial (F ∘ e) (reorder e I) x W)

theorem scanBudget_le (k b n m : ℕ) :
    scanBudget k b n m ≤
      2 * (1 + k * (k + 1) ^ (b - 1) * (b + 2) + 10 * (k + 2)) * (n + m + 1) ^ 4 := by
  let L := n + m + 1
  have hl : 1 ≤ L := by unfold L; omega
  have hm : m ≤ L := by unfold L; omega
  have hl3 : L ≤ L ^ 3 := le_self_pow₀ hl (by decide)
  have hc : 1 + (b + 1) * m ≤ (b + 2) * L ^ 3 := by
    calc
      _ ≤ L ^ 3 + (b + 1) * L ^ 3 :=
        Nat.add_le_add (hl.trans hl3) (Nat.mul_le_mul_left _ (hm.trans hl3))
      _ = _ := by ring
  have hd : tableBudget m k ≤ 5 * (k + 2) * L ^ 3 := by
    have h1 : (2 * m) ^ 2 + 1 ≤ (2 * L) ^ 2 + L ^ 2 :=
      Nat.add_le_add (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hm) _)
        (one_le_pow₀ hl)
    have h2 : k + 2 * m ≤ k * L + 2 * L :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ hl) (Nat.mul_le_mul_left _ hm)
    exact (Nat.mul_le_mul h1 h2).trans_eq (by ring)
  have hn : n + n / 2 + 1 ≤ 2 * L := by unfold L; omega
  unfold scanBudget
  refine (Nat.mul_le_mul hn (Nat.add_le_add (Nat.add_le_add (hm.trans hl3)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc))) (Nat.mul_le_mul_left _ hd))).trans_eq ?_
  unfold L
  ring

/-- The exponent of the scan bound is independent of the width. -/
theorem measuredRepair_polynomial (k b : ℕ) :
    ∃ C : ℕ, ∀ (n m : ℕ) (F : Formula n m), (∀ j, (F j).vars.card ≤ k) →
      ∀ I x W, (measuredRepair b F I x W).2 ≤ C * (n + m + 1) ^ 4 := by
  exact ⟨_, fun n m _ hw _ _ _ ↦ (measuredRepair_le hw b).trans (scanBudget_le k b n m)⟩

end

end

end Papers.arxiv_2611_05981.LocalRepair
