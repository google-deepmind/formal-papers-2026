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

public import Papers.arxiv_2611_05981.ConnectCostScan

/-!
# Finite tables and routing calls in Algorithm 2

Each row is materialized before any table lookups. This avoids repeating
endpoint walks or repairs when both neighboring bridges need their results.
Routing is counted in calls to Algorithm 4, including a failed call.
-/

namespace Papers.arxiv_2611_05981.ConnectCost

public section

open Finset Augmentation Spread BooleanFunction ConnectAlgorithm

variable {n k m b t : ℕ}

variable {A : Type}

/-- Tabulate costed rows and add their charges once. Lookups beyond the
allocated range return the supplied default. -/
@[expose] def table (a : A) (b : ℕ) (f : ℕ → A × ℕ) : (ℕ → A) × ℕ :=
  let rows := List.ofFn (fun i : Fin b ↦ f i)
  ((fun i ↦ (rows[i]?.map Prod.fst).getD a), (rows.map Prod.snd).sum)

theorem table_get (a : A) (f : ℕ → A × ℕ) {i : ℕ} (hi : i < b) :
    (table a b f).1 i = (f i).1 := by
  simp [table, List.getElem?_ofFn, hi]

theorem table_cost (a : A) (f : ℕ → A × ℕ) {L : ℕ} (h : ∀ i < b, (f i).2 ≤ L) :
    (table a b f).2 ≤ b * L := by
  simp only [table, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  refine (sum_le_sum fun i : Fin b ↦ fun _ ↦ h i i.isLt).trans_eq ?_
  rw [sum_const, card_fin, smul_eq_mul]

/-- The list of bridge moves paired with the number of calls to FindPath. -/
@[expose] def routes (F : Formula n m) (y a : ℕ → Assignment n) :
    ℕ → Option (List (Fin n)) × ℕ
  | 0 => (some [], 0)
  | i + 1 =>
    let p := routes F y a i
    match p.1 with
    | none => (none, p.2)
    | some w => ((findPath F univ (y i) (y (i + 1)) (a i)).map (w ++ ·), p.2 + 1)

theorem routes_cost (F : Formula n m) (y a : ℕ → Assignment n) (b : ℕ) :
    (routes F y a b).2 ≤ b := by
  induction b with
  | zero => exact le_rfl
  | succ i ih =>
    rw [routes]
    split
    · exact ih.trans (Nat.le_succ _)
    · exact Nat.succ_le_succ ih

theorem routes_eq (F : Formula n m) {y a y' a' : ℕ → Assignment n}
    (hy : ∀ i ≤ b, y i = y' i) (ha : ∀ i < b, a i = a' i) :
    (routes F y a b).1 = connectBridges F univ y' a' b := by
  induction b with
  | zero => rfl
  | succ i ih =>
    rw [routes, connectBridges]
    rw [ih (fun j hj ↦ hy j (by omega)) (fun j hj ↦ ha j (by omega)),
      hy i (by omega), hy (i + 1) le_rfl, ha i (by omega)]
    cases connectBridges F univ y' a' i with
    | none => rfl
    | some w =>
      cases findPath F univ (y' i) (y' (i + 1)) (a' i) <;> rfl

/-- Output and three distinct charges for an invocation of Algorithm 2. -/
structure Result (n : ℕ) where
  /-- The returned path, if any. -/
  path : Option (List (Fin n))
  /-- Clause headers, literal and coordinate operations, and proposals. -/
  scans : ℕ
  /-- Invocations of the supplied repair rule. -/
  repairs : ℕ
  /-- Routing calls, including the separate direct route if there are no clauses. -/
  routing : ℕ

/-- Optional returned variable set and target assignment. -/
abbrev Answer (n : ℕ) := Option (Finset (Fin n) × Assignment n)

/-- Internal vertex calls only. The first row is reserved for the endpoint. -/
@[expose] def vertices (b : ℕ) (call : ℕ → Finset (Fin n) → Answer n) :=
  table (none : Answer n) b (fun i ↦ if i = 0 then (none, 0) else (call i ∅, 1))

/-- Call the repair procedure on the disagreement set and the two available
vertex repair sets. Only rows strictly below the block count are allocated. -/
@[expose] def bridges (b : ℕ) (x : ℕ → Assignment n) (p : ℕ → Answer n)
    (call : ℕ → Finset (Fin n) → Answer n) :=
  let U := fun i ↦ ((p i).getD (∅, x i)).1
  table (none : Answer n) b (fun i ↦ (call i (bridgeSet x U i), 1))

/-- Run both tables even when an earlier entry failed. Count one coordinate
comparison per bit of the disagreement mask in each bridge. -/
@[expose] def join (F : Formula n m) (b : ℕ) (x : ℕ → Assignment n)
    (call : ℕ → Finset (Fin n) → Answer n) (left right : List (Fin n)) : Result n :=
  let p := vertices b call
  let q := bridges b x p.1 call
  if (∀ i : Fin b, i.val ≠ 0 → (p.1 i).isSome) ∧ (∀ i : Fin b, (q.1 i).isSome) then
    let y := fun i ↦ ((p.1 i).getD (∅, x i)).2
    let a := fun i ↦ ((q.1 i).getD (∅, x i)).2
    let w := routes F y a b
    ⟨w.1.map (fun l ↦ left ++ l ++ right.reverse), b * n, p.2 + q.2, w.2⟩
  else ⟨none, b * n, p.2 + q.2, 0⟩

theorem join_cost (F : Formula n m) (b : ℕ) (x : ℕ → Assignment n)
    (call : ℕ → Finset (Fin n) → Answer n) (l r : List (Fin n)) :
    let q := join F b x call l r
    q.scans = b * n ∧ q.repairs ≤ 2 * b ∧ q.routing ≤ b := by
  have hp : (vertices b call).2 ≤ b * 1 := by
    unfold vertices
    apply table_cost
    intro i _
    split <;> simp
  have hq : (bridges b x (vertices b call).1 call).2 ≤ b * 1 := by
    unfold bridges
    exact table_cost _ _ (fun _ _ ↦ le_rfl)
  dsimp only [join]
  split
  · exact ⟨rfl, by dsimp only; omega, routes_cost _ _ _ _⟩
  · exact ⟨rfl, by dsimp only; omega, Nat.zero_le _⟩

end

end Papers.arxiv_2611_05981.ConnectCost
