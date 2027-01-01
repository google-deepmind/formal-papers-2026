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

public import Papers.arxiv_2611_05981.ConnectAlgorithm
import Mathlib.Tactic.Ring

/-!
# Counting literal scans and coordinate operations in Algorithm 2

A scan reads one clause header, then each literal once per tested assignment.
The first component accumulates failed tests, the second the number of reads.
This evaluator scans all occurrences, including duplicates, without stopping
at a failed literal. A copied flip and an assignment comparison each charge
one operation per coordinate. The step additionally reads one proposal.
-/

namespace Papers.arxiv_2611_05981.ConnectCost

public section

open Finset Augmentation Spread BooleanFunction ConnectAlgorithm

variable {n k m b t : ℕ}

/-- Per-clause read count and failure indicator. A retention assignment
activates the two-assignment test used by a proposal. -/
@[expose] def inspect (z : Option (Assignment n)) (x : Assignment n) (c : RandomClause n k) :
    ℕ × ℕ :=
  let C := drawClause c
  let a := decide (sat C x).Nonempty
  match z with
  | none => (if a then 0 else 1, 1 + C.vars.card)
  | some y =>
    let h := decide (sat C y).Nonempty
    (if h && !a then 1 else 0, 1 + 2 * C.vars.card)

/-- One full pass over a multiset of clauses. -/
@[expose] def scan (S : Multiset (RandomClause n k)) (z : Option (Assignment n))
    (x : Assignment n) : ℕ × ℕ :=
  (S.map (inspect z x)).sum

theorem scan_cost (S : Multiset (RandomClause n k)) (z : Option (Assignment n))
    (x : Assignment n) :
    (scan S z x).2 = S.card * (1 + (if z.isSome then 2 else 1) * k) := by
  induction S using Multiset.induction_on with
  | empty => simp [scan]
  | @cons c S ih =>
    have hc : (drawClause c).vars.card = k := (mem_powersetCard.mp c.1.property).2
    change ((S.map (inspect z x)).sum).2 = _ at ih
    rw [scan, Multiset.map_cons, Multiset.sum_cons, Prod.snd_add, ih, Multiset.card_cons]
    cases z <;> simp [inspect, hc] <;> ring

theorem scan_ok (S : Multiset (RandomClause n k)) (z x : Assignment n) :
    (scan S (some z) x).1 = 0 ↔
      ∀ c ∈ S, (sat (drawClause c) z).Nonempty → (sat (drawClause c) x).Nonempty := by
  induction S using Multiset.induction_on with
  | empty => simp [scan]
  | @cons c S ih =>
    rw [scan, Multiset.map_cons, Multiset.sum_cons, Prod.fst_add, Nat.add_eq_zero_iff]
    rw [scan] at ih
    rw [ih]
    by_cases hz : (sat (drawClause c) z).Nonempty <;>
      by_cases hx : (sat (drawClause c) x).Nonempty <;> simp [inspect, hz, hx]

theorem scan_all (S : Multiset (RandomClause n k)) (x : Assignment n) :
    (scan S none x).1 = 0 ↔ ∀ c ∈ S, (sat (drawClause c) x).Nonempty := by
  induction S using Multiset.induction_on with
  | empty => simp [scan]
  | @cons c S ih =>
    rw [scan, Multiset.map_cons, Multiset.sum_cons, Prod.fst_add, Nat.add_eq_zero_iff]
    rw [scan] at ih
    rw [ih]
    simp [inspect, nonempty_iff_ne_empty]

theorem scan_bag (d : FormulaDraw n k m) (x : Assignment n) :
    (scan (bag d) none x).1 = 0 ↔ Satisfies (drawFormula d) univ x := by
  rw [scan_all]
  simp [bag, Multiset.mem_sum, Satisfies, drawFormula]

theorem bag_length (d : FormulaDraw n k m) : (bag d).card = m := by
  simp [bag, Multiset.card_sum]

/-- Evaluate one proposal, scanning both assignments even on a stay coin. -/
@[expose] def step (S : Multiset (RandomClause n k)) (z x : Assignment n) (u : Fin n × Bool) :
    Assignment n × ℕ :=
  let y := flipCoord u.1 x
  let q := scan S (some z) y
  (if u.2 = true ∧ q.1 = 0 then y else x, q.2 + n + 1)

theorem step_eq (S : Multiset (RandomClause n k)) (z x : Assignment n) (u : Fin n × Bool) :
    (step S z x u).1 = multisetStep S z x u := by
  classical
  simp only [step, multisetStep, scan_ok]

/-- Keep the terminal state and the accepted coordinates in one traversal. -/
@[expose] def walk (S : Multiset (RandomClause n k)) (z : Assignment n) :
    Assignment n → List (Fin n × Bool) → (Assignment n × List (Fin n)) × ℕ
  | x, [] => ((x, []), 0)
  | x, u :: us =>
    let p := step S z x u
    let q := walk S z p.1 us
    let w := if p.1 = x then q.1.2 else u.1 :: q.1.2
    ((q.1.1, w), p.2 + n + q.2)

theorem walk_eq (S : Multiset (RandomClause n k)) (z x : Assignment n)
    (us : List (Fin n × Bool)) :
    (walk S z x us).1 = (us.foldl (multisetStep S z) x, moves S z x us) := by
  induction us generalizing x with
  | nil => rfl
  | cons u us ih => simp only [walk, step_eq, ih, moves, List.foldl_cons]

theorem walk_cost (S : Multiset (RandomClause n k)) (z x : Assignment n)
    (us : List (Fin n × Bool)) :
    (walk S z x us).2 = us.length * (S.card * (1 + 2 * k) + 2 * n + 1) := by
  induction us generalizing x with
  | nil => simp [walk]
  | cons u us ih =>
    rw [walk, List.length_cons]
    dsimp only
    rw [ih]
    simp only [step, scan_cost, Option.isSome_some, ↓reduceIte]
    ring

end

end Papers.arxiv_2611_05981.ConnectCost
