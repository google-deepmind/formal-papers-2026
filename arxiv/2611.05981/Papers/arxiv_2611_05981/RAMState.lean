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

public import Papers.arxiv_2611_05981.RAMBranch
public import Papers.arxiv_2611_05981.BFSPairCost
public import Papers.arxiv_2611_05981.RepairAlgorithm

/-!
# Linear scans of a repair state
-/

namespace Papers.arxiv_2611_05981.RepairRAM

public section

section

open Finset LocalRepair

variable {n m k b : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)} {s t : State F I x}

open RepairBFS

/-- List entries visited in a pass over the current forest. The
full tables of a piece are shared, and only the supports are traversed. -/
@[expose] def visits (s : State F I x) :=
  ∑ p ∈ s.forest, (1 + p.tree.vars.card + p.jobs.card)

theorem visits_le (hv : Valid s W k) : visits s ≤ 3 * n := by
  have h : (∑ p ∈ s.forest, p.tree.vars.card) = s.trees.card := by
    rw [State.trees, card_biUnion]
    exact fun p hp q hq ↦ hv.disjoint_vars p hp q hq
  calc
    visits s ≤ ∑ p ∈ s.forest, 3 * p.tree.vars.card := by
      refine sum_le_sum fun p _ ↦ ?_
      rw [p.card_jobs]
      have := card_pos.mpr (show p.tree.vars.Nonempty from ⟨_, p.tree.root_mem⟩)
      omega
    _ ≤ 3 * n := by
      rw [← mul_sum, h]
      exact Nat.mul_le_mul_left _ ((card_le_univ _).trans_eq (Fintype.card_fin _))

/-- Mark live variables and jobs, scan for the first eligible clause, then
insert one tree or mark the new matching and filter intersecting trees.
The bound also pays for copying the state directories on a transition. -/
@[expose] def scan (s : State F I x) :=
  64 * (n + m + 1 + visits s) + 16 * ∑ j, (F j).vars.card

theorem scan_le (hw : ∀ j, (F j).vars.card ≤ k) (hv : Valid s W k) :
    scan s ≤ (256 + 16 * k) * (n + m + 1) := by
  have ha := sum_le_sum (s := univ) (fun j _ ↦ hw j)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at ha
  rw [scan, add_mul, mul_assoc 16]
  exact Nat.add_le_add (by have := visits_le hv; omega)
    (Nat.mul_le_mul_left _ (ha.trans (Nat.mul_le_mul_left _ (by omega))))

theorem compact_initial (F : Formula n m) (I : Finset (Fin m))
    (x : Assignment n) (W : Finset (Fin n)) : Compact (initial F I x W).M := by
  simp [Compact, initial]

theorem compact_step (hc : Compact s.M) {f : Search F I x}
    (he : step f s = .inr t) : Compact t.M := by
  unfold step at he
  split at he
  · contradiction
  split at he
  next p _ =>
    obtain rfl := Sum.inr.inj he
    by_cases hp : p.tree.root ∉ s.trees
    · rw [put, dite_eq_left hp]
      exact hc
    · rw [put, dite_eq_right hp]
      exact hc
  split at he
  next N hn =>
    obtain rfl := Sum.inr.inj he
    exact compact_augment hn
  · contradiction

end

end

end Papers.arxiv_2611_05981.RepairRAM
