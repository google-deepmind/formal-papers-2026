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

public import Papers.arxiv_2611_05981.ConnectCostJoin
public import Papers.arxiv_2611_05981.ConnectCostVerify
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scan bound for Algorithm 2

The evaluator caches all interpolation rows. It computes both endpoint
move lists separately, also for zero blocks. A scan unit is one clause
header, one literal read, one proposal read, or one coordinate copied or
compared. The initial augmentation charges a header per input occurrence
and two literal passes on each auxiliary occurrence. No scan count is
assigned to the internals of repair or routing, which have separate call
counts. This accounting excludes list management, set union, randomness
generation and the implementation cost of arithmetic.
-/

namespace Papers.arxiv_2611_05981.ConnectCost

public section

open Finset Augmentation Spread BooleanFunction ConnectAlgorithm

variable {n k m b t : ℕ}

theorem augmented_card (d a : FormulaDraw n k m) (σ τ : Assignment n) :
    (augmented σ τ d a).card ≤ 2 * m := by
  rw [augmented, Multiset.card_add, bag_length, retained, Multiset.card_sum, two_mul]
  apply Nat.add_le_add_left
  refine le_trans (b := ∑ _ : Fin m, 1) (sum_le_sum fun i _ ↦ ?_) (by simp)
  split <;> simp

/-- Cache the interpolation assignment and terminal assignment for each
index from zero through the number of blocks. -/
@[expose] def rows (S : Multiset (RandomClause n k)) (σ τ : Assignment n)
    (b : ℕ) (u : List (Fin n × Bool)) :=
  table (σ, σ) (b + 1) fun i ↦
    let z := interpolate σ τ b i
    let q := walk S z z u
    ((z, q.1.1), n + q.2)

/-- Counted evaluation of the candidate, with cached repair calls. -/
@[expose] def attempt (R : RepairRule n k) (b : ℕ) (d a : FormulaDraw n k m)
    (σ τ : Assignment n) (us : Schedule n t) : Result n :=
  let S := augmented σ τ d a
  let u := List.ofFn us
  let p := rows S σ τ b u
  let l := walk S σ σ u
  let r := walk S τ τ u
  let q := join (drawFormula d) b (fun i ↦ (p.1 i).2)
    (fun i ↦ R S (p.1 i).1 (p.1 i).2) l.1.2 r.1.2
  { q with scans := m * (2 + 2 * k) + p.2 + l.2 + r.2 + q.scans }

theorem attempt_eq (R : RepairRule n k) (b : ℕ) (d a : FormulaDraw n k m)
    (σ τ : Assignment n) (us : Schedule n t) :
    (attempt R b d a σ τ us).path = candidate R b d a σ τ us := by
  dsimp only [attempt, candidate]
  rw [walk_eq, walk_eq]
  refine join_eq _ _ _ ?_ ?_
  · intro i hi
    unfold rows
    rw [table_get _ _ (Nat.lt_succ_of_le hi)]
    simp only [walk_eq, multisetTerminal]
  · intro i hi
    unfold rows
    rw [table_get _ _ (by omega : i < b + 1)]
    simp only [walk_eq, multisetTerminal]

/-- Charge for a single walk on the largest possible augmented draw. -/
@[expose] def walkBudget (n k m t : ℕ) :=
  t * (2 * m * (1 + 2 * k) + 2 * n + 1)

/-- The candidate scan budget, excluding the final candidate test. -/
@[expose] def attemptBudget (n k m b t : ℕ) :=
  m * (2 + 2 * k) + (b + 1) * (n + walkBudget n k m t) +
    walkBudget n k m t + walkBudget n k m t + b * n

theorem attempt_cost (R : RepairRule n k) (b : ℕ) (d a : FormulaDraw n k m)
    (σ τ : Assignment n) (us : Schedule n t) :
    let q := attempt R b d a σ τ us
    q.scans ≤ attemptBudget n k m b t ∧ q.repairs ≤ 2 * b ∧ q.routing ≤ b := by
  let S := augmented σ τ d a
  let u := List.ofFn us
  let p := rows S σ τ b u
  have hw (x : Assignment n) : (walk S x x u).2 ≤ walkBudget n k m t := by
    rw [walk_cost, walkBudget, List.length_ofFn]
    have hS : S.card ≤ 2 * m := augmented_card d a σ τ
    gcongr
  have hp : p.2 ≤ (b + 1) * (n + walkBudget n k m t) :=
    table_cost _ _ (fun i _ ↦ Nat.add_le_add_left (hw (interpolate σ τ b i)) _)
  obtain ⟨hs, hc, hf⟩ := join_cost (drawFormula d) b (fun i ↦ (p.1 i).2)
    (fun i ↦ R S (p.1 i).1 (p.1 i).2) (walk S σ σ u).1.2 (walk S τ τ u).1.2
  exact ⟨Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hp _) (hw σ))
    (hw τ)) hs.le, hc, hf⟩

/-- Full counted version of Connect. A zero-clause draw needs a single
Hamming distance computation before invoking direct greedy routing. -/
@[expose] def run (R : RepairRule n k) (b : ℕ) (d a : FormulaDraw n k m)
    (σ τ : Assignment n) (us : Schedule n t) : Result n :=
  if m = 0 then ⟨greedyRoute (drawFormula d) univ τ (hammingDist σ τ) σ, n, 0, 1⟩
  else
    let q := attempt R b d a σ τ us
    let f := finish d σ τ (2 * t + 2 * b * n) q.path
    { q with path := f.1, scans := q.scans + f.2 }

theorem run_eq (R : RepairRule n k) (b : ℕ) (d a : FormulaDraw n k m)
    (σ τ : Assignment n) (us : Schedule n t) :
    (run R b d a σ τ us).path = connect R b d a σ τ us := by
  by_cases h : m = 0
  · simp only [run, connect, ite_eq_left h]
  · simp only [run, connect, ite_eq_right h, finish_eq, attempt_eq]
    rfl

/-- Scan budget for all branches, including failed calls and failed verifications. -/
@[expose] def budget (n k m b t : ℕ) :=
  n + (attemptBudget n k m b t + (2 * t + 2 * b * n + 1) * (m * (1 + k) + n))

theorem run_cost (R : RepairRule n k) (b : ℕ) (d a : FormulaDraw n k m)
    (σ τ : Assignment n) (us : Schedule n t) :
    let q := run R b d a σ τ us
    q.scans ≤ budget n k m b t ∧ q.repairs ≤ 2 * b ∧ q.routing ≤ b + 1 := by
  dsimp only [run]
  split
  · exact ⟨Nat.le_add_right _ _, Nat.zero_le _, by dsimp only; omega⟩
  · obtain ⟨hs, hc, hf⟩ := attempt_cost R b d a σ τ us
    exact ⟨(Nat.add_le_add hs (finish_cost _ _ _ _ _)).trans (Nat.le_add_left _ _),
      hc, hf.trans (Nat.le_succ _)⟩

/-- At a linear schedule length the scan count has absolute exponent two
in the input dimensions. The coefficient depends on width, blocks and the
number of proposals per variable. -/
theorem budget_quadratic (n k m b T : ℕ) :
    budget n k m b (T * n) ≤ budget 1 k 1 b T * (n + m + 1) ^ 2 := by
  let x := n + m + 1
  have hn : n ≤ x := by unfold x; omega
  have hm : m ≤ x := by unfold x; omega
  have hx : 1 ≤ x := by unfold x; omega
  have h2 : x ≤ x ^ 2 := le_self_pow₀ hx (by decide)
  have hn' := hn.trans h2
  have hm' := hm.trans h2
  have hw : walkBudget n k m (T * n) ≤ walkBudget 1 k 1 T * x ^ 2 := by
    unfold walkBudget
    calc
      _ ≤ T * x * (2 * x * (1 + 2 * k) + 2 * x + x) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hn)
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm))
            (Nat.mul_le_mul_left _ hn)) hx)
      _ = _ := by ring
  have ha : attemptBudget n k m b (T * n) ≤ attemptBudget 1 k 1 b T * x ^ 2 := by
    unfold attemptBudget
    calc
      _ ≤ x ^ 2 * (2 + 2 * k) + (b + 1) * (x ^ 2 + walkBudget 1 k 1 T * x ^ 2) +
          walkBudget 1 k 1 T * x ^ 2 + walkBudget 1 k 1 T * x ^ 2 + b * x ^ 2 := by gcongr
      _ = _ := by ring
  unfold budget
  calc
    _ ≤ x ^ 2 + (attemptBudget 1 k 1 b T * x ^ 2 +
        (2 * (T * x) + 2 * b * x + x) * (x * (1 + k) + x)) := by
      refine Nat.add_le_add hn' (Nat.add_le_add ha (Nat.mul_le_mul ?_ ?_))
      · exact Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn)) (Nat.mul_le_mul_left _ hn)) hx
      · exact Nat.add_le_add (Nat.mul_le_mul_right _ hm) hn
    _ = _ := by unfold x; ring

/-- Same result as Connect, with an explicit quadratic scan bound and
separate bounds on the number of black-box calls. -/
theorem counted_connect (R : RepairRule n k) (b T : ℕ) (d a : FormulaDraw n k m)
    (σ τ : Assignment n) (us : Schedule n (T * n)) :
    let q := run R b d a σ τ us
    q.path = connect R b d a σ τ us ∧
      q.scans ≤ budget 1 k 1 b T * (n + m + 1) ^ 2 ∧ q.repairs ≤ 2 * b ∧ q.routing ≤ b + 1 := by
  obtain ⟨hs, hc, hf⟩ := run_cost R b d a σ τ us
  exact ⟨run_eq R b d a σ τ us, hs.trans (budget_quadratic n k m b T), hc, hf⟩

end

end Papers.arxiv_2611_05981.ConnectCost
