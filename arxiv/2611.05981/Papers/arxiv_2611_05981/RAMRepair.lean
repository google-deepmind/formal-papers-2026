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

public import Papers.arxiv_2611_05981.RAMDigits
public import Papers.arxiv_2611_05981.RAMFinish

/-!
# Word RAM time for Algorithm 3
-/

namespace Papers.arxiv_2611_05981.RepairRAM

public section

section

open Finset LocalRepair

variable {n m k b : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)} {s t : State F I x}

theorem sorted_size (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) (k : ℕ) :
    (sorted F I x k).1.toArray.size = m := by
  rw [sorted_eq, List.size_toArray]
  exact (arrange_perm F I x k).length_eq.trans List.length_finRange

/-- Store the forward permutation in an array. The inverse permutation is
never queried. The overhead also covers the new subformula bitmap. -/
@[expose] def directory (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) (k : ℕ) :
    (Fin m → Fin m) × ℕ :=
  let z := sorted F I x k
  let t := z.1.toArray
  (fun i ↦ t[i.val]'(by rw [show t.size = m from sorted_size F I x k]; exact i.isLt),
    z.2 + 16 * (m + 1))

theorem directory_eq (hw : ∀ j, (F j).vars.card ≤ k) (I : Finset (Fin m)) (x : Assignment n) :
    (directory F I x k).1 = reindex F I x := by
  funext i
  simp only [directory, List.getElem_toArray, sorted_eq, arrange_eq hw]
  rfl

/-- Run the counted implementation on the original unsorted formula. -/
@[expose] def solve (k b : ℕ) (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n)
    (W : Finset (Fin n)) : Option (Finset (Fin n) × Assignment n) × ℕ :=
  let d := directory F I x k
  let p := process k b (F ∘ d.1) (univ.filter fun i ↦ d.1 i ∈ I) x W
  (p.1, d.2 + p.2)

theorem solve_eq (hw : ∀ j, (F j).vars.card ≤ k) (b : ℕ) :
    (solve k b F I x W).1 = repair b F I x W := by
  simp only [solve, process_eq, directory_eq hw, repair, reorder]

/-- Total coefficient, independent of both dimensions and of the subformula. -/
@[expose] def repairFactor (k b : ℕ) := digitFactor k + 16 + loopFactor k b

theorem solve_le (hw : ∀ j, (F j).vars.card ≤ k)
    (hb : ∀ a : ℕ, a ≤ b ↔ (a : ℝ) ≤ Real.log k ^ 6) :
    (solve k b F I x W).2 ≤ repairFactor k b * ((n + 1) * (n + m + 1)) := by
  have hh : m + 1 ≤ (n + 1) * (n + m + 1) :=
    (show m + 1 ≤ n + m + 1 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  rw [repairFactor, add_mul, add_mul]
  refine Nat.add_le_add
    (Nat.add_le_add (sorted_le F I x k) (Nat.mul_le_mul_left 16 hh)) ?_
  exact process_le (F := F ∘ (directory F I x k).1) (fun j ↦ hw _) hb

/-- Running time in Lemma 7.4, including failed searches. -/
theorem quadratic_repair (hn : 0 < n) (hw : ∀ j, (F j).vars.card ≤ k) :
    (solve k (cutoff k) F I x W).1 = repair (cutoff k) F I x W ∧
    (solve k (cutoff k) F I x W).2 ≤ 4 * repairFactor k (cutoff k) * n * (n + m) := by
  refine ⟨solve_eq hw _, (solve_le hw (cutoff_spec k)).trans ?_⟩
  rw [mul_comm 4, mul_assoc, mul_assoc, ← mul_assoc 4, show 4 = 2 * 2 by rfl,
    mul_assoc 2 2, mul_comm 2 (2 * n), mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

end

end

end Papers.arxiv_2611_05981.RepairRAM
