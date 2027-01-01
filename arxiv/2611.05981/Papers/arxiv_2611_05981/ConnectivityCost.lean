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

public import Papers.arxiv_2611_05981.ConnectivityExecute
public import Papers.arxiv_2611_05981.ConnectCost
public import Papers.arxiv_2611_05981.RepairCost
public import Papers.arxiv_2611_05981.RouteCost
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Scan allowances for the executable connectivity algorithm
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

open Finset

section

open Augmentation ConnectEvents LocalRepair

variable {n k m : ℕ}

/-- Meter the call after the same canonical enumeration used by the repair rule. -/
@[expose] def repairMeter (limit : ℕ) (S : Multiset (RandomClause n k))
    (z x : Assignment n) (W : Finset (Fin n)) :=
  let d := (canonicalList S).get
  measuredRepair limit (drawFormula d) (maskAt d z) x W

theorem repairMeter_eq (limit : ℕ) (S : Multiset (RandomClause n k))
    (z x : Assignment n) (W : Finset (Fin n)) :
    (repairMeter limit S z x W).1 = ruleWith limit S z x W := by
  simp only [repairMeter, measuredRepair_eq, ruleWith]

private theorem scan_mono {l : ℕ} (limit : ℕ) (h : l ≤ m) :
    scanBudget k limit n l ≤ scanBudget k limit n m := by
  unfold scanBudget tableBudget
  gcongr

/-- This allowance covers every repair call on the augmented multiset, including
failed calls and the case of repeated clauses. -/
theorem repairMeter_le (limit : ℕ) (d a : FormulaDraw n k m) (σ τ z x : Assignment n)
    (W : Finset (Fin n)) :
    (repairMeter limit (augmented σ τ d a) z x W).2 ≤ scanBudget k limit n (2 * m) := by
  let S := augmented σ τ d a
  have hl : (canonicalList S).length ≤ 2 * m := by
    rw [← ConnectCost.bag_length (canonicalList S).get, bag_canonical]
    exact ConnectCost.augmented_card d a σ τ
  let g : FormulaDraw n k (canonicalList S).length := (canonicalList S).get
  have hw (j : Fin (canonicalList S).length) : (drawFormula g j).vars.card ≤ k :=
    (mem_powersetCard.mp (g j).1.property).2.le
  exact (measuredRepair_le hw limit).trans (scan_mono limit hl)

/-- Each bridge uses the input formula and all original clause indices,
including duplicates. The bound also applies to failed routing calls. -/
theorem findMeter (d : FormulaDraw n k m) (y y' t : Assignment n) :
    let p := RouteCost.find (drawFormula d) univ y y' t
    p.1 = findPath (drawFormula d) univ y y' t ∧
      p.2 ≤ (13 + 2 * k) * n * (n + m) := by
  have hw (j : Fin m) (_ : j ∈ univ) : (drawFormula d j).vars.card ≤ k :=
    (mem_powersetCard.mp (d j).1.property).2.le
  simpa only [card_fin] using RouteCost.find_bound (y := y) (y' := y') (t := t) hw

/-- The same allowance suffices for the direct greedy branch in the absence
of clauses. Its initial Hamming distance is charged by the caller. -/
theorem greedyMeter (d : FormulaDraw n k m) (σ τ : Assignment n) :
    let p := RouteCost.greedy (drawFormula d) univ τ (hammingDist σ τ) σ
    p.1 = greedyRoute (drawFormula d) univ τ (hammingDist σ τ) σ ∧
      p.2 ≤ (13 + 2 * k) * n * (n + m) := by
  have hw (j : Fin m) (_ : j ∈ univ) : (drawFormula d j).vars.card ≤ k :=
    (mem_powersetCard.mp (d j).1.property).2.le
  have hd : hammingDist σ τ ≤ n := by
    simpa using hammingDist_le_card_fintype (x := σ) (y := τ)
  simpa only [card_fin] using RouteCost.greedy_bound (z := σ) (t := τ) hw hd

/-- At fixed width, tree budget, block count and proposals per variable, the
walk and verification scans plus worst-case scan allowances for every repair
and routing invocation are bounded by a polynomial of absolute degree four. -/
theorem counted_execution (k limit b T : ℕ) :
    ∃ C : ℕ, ∀ (n m : ℕ) (d a : FormulaDraw n k m) (σ τ : Assignment n)
      (us : Schedule n (T * n)),
      let q := ConnectCost.run (ruleWith limit) b d a σ τ us
      q.path = execute limit b d a σ τ us ∧ q.routing ≤ b + 1 ∧
        q.scans + q.repairs * scanBudget k limit n (2 * m) +
          q.routing * ((13 + 2 * k) * n * (n + m)) ≤ C * (n + m + 1) ^ 4 := by
  let A := 2 * (1 + k * (k + 1) ^ (limit - 1) * (limit + 2) + 10 * (k + 2))
  refine ⟨ConnectCost.budget 1 k 1 b T + 2 * b * (A * 16) + (b + 1) * (13 + 2 * k), ?_⟩
  intro n m d a σ τ us
  obtain ⟨hp, hs, hr, ht⟩ := ConnectCost.counted_connect (ruleWith limit) b T d a σ τ us
  refine ⟨hp, ht, ?_⟩
  let L := n + m + 1
  have h : n + 2 * m + 1 ≤ 2 * L := by unfold L; omega
  have h4 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by unfold L; omega) (by decide)
  have hm : scanBudget k limit n (2 * m) ≤ A * (2 * L) ^ 4 :=
    (scanBudget_le k limit n (2 * m)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
  have hroute : (13 + 2 * k) * n * (n + m) ≤ (13 + 2 * k) * L ^ 4 := by
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ (le_trans ?_ h4)
    rw [sq]
    unfold L
    exact Nat.mul_le_mul (by omega) (by omega)
  refine (Nat.add_le_add (Nat.add_le_add (hs.trans (Nat.mul_le_mul_left _ h4))
    (Nat.mul_le_mul hr hm)) (Nat.mul_le_mul ht hroute)).trans_eq ?_
  unfold L
  ring

end

end

end Papers.arxiv_2611_05981.Connectivity
