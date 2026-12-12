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

public import Papers.arxiv_2611_05981.FindPath
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Scan accounting for arbitrary invocations of Algorithm 4

Every attempt pays for the full clause and variable passes of `stepScans`,
even if no candidate exists. Each selected flip records one coordinate and
one assignment of length `n`, including records subsequently discarded on
failure. Exhaustion of the fuel charges the equality test on all coordinates.
The two-branch evaluator additionally counts the initial path vertex and
each Hamming distance it actually requests. As in Lemma 7.5 the scan count
excludes data-structure operations on finite sets and lists.
-/

namespace Papers.arxiv_2611_05981.RouteCost

public section

open BooleanFunction Finset

variable {n m k d : ℕ} {F : Formula n m} {I : Finset (Fin m)}
  {t z y y' : Assignment n}

/-- A greedy branch with its scan and output charges. The initial vertex
and the Hamming distance supplying the fuel belong to the caller. -/
@[expose] def greedy (F : Formula n m) (I : Finset (Fin m)) (t : Assignment n) :
    ℕ → Assignment n → Option (List (Fin n)) × ℕ
  | 0, z => (if z = t then some [] else none, n)
  | d + 1, z =>
    let A := candidates F I z t
    if h : A.Nonempty then
      let i := A.min' h
      let p := greedy F I t d (flipCoord i z)
      (p.1.map (i :: ·), p.2 + stepScans F I + (1 + n))
    else (none, stepScans F I)

/-- Counting does not change the path or the place at which a branch fails. -/
theorem greedy_eq (F : Formula n m) (I : Finset (Fin m)) (t : Assignment n)
    (d : ℕ) (z : Assignment n) :
    (greedy F I t d z).1 = greedyRoute F I t d z := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih =>
    simp only [greedy, greedyRoute]
    split
    · rw [ih]
    · rfl

/-- Cost for any fuel and any assignment, with no satisfaction hypothesis. -/
theorem greedy_cost (F : Formula n m) (I : Finset (Fin m)) (t : Assignment n)
    (d : ℕ) (z : Assignment n) :
    (greedy F I t d z).2 ≤ n + d * (stepScans F I + (1 + n)) := by
  induction d generalizing z with
  | zero => simp [greedy]
  | succ d ih =>
    rw [greedy, Nat.succ_mul]
    split
    · next h =>
      have ht := ih (flipCoord ((candidates F I z t).min' h) z)
      dsimp only
      omega
    · dsimp only
      omega

/-- The full two-branch evaluator avoids starting the second branch if
the first fails. The copy of the starting vertex is charged once. -/
@[expose] def find (F : Formula n m) (I : Finset (Fin m)) (y y' t : Assignment n) :
    Option (List (Fin n)) × ℕ :=
  let a := greedy F I t (hammingDist y t) y
  match a.1 with
  | none => (none, 2 * n + a.2)
  | some l =>
    let b := greedy F I t (hammingDist y' t) y'
    (b.1.map (fun r ↦ l ++ r.reverse), 3 * n + a.2 + b.2)

theorem find_eq (F : Formula n m) (I : Finset (Fin m)) (y y' t : Assignment n) :
    (find F I y y' t).1 = findPath F I y y' t := by
  simp only [find, greedy_eq, findPath]
  cases greedyRoute F I t (hammingDist y t) y with
  | none => rfl
  | some l =>
    cases greedyRoute F I t (hammingDist y' t) y' <;> rfl

/-- On success the counted work agrees with the charge in the existing
successful-path scan bound of Lemma 7.5. -/
theorem greedy_exact {w : List (Fin n)} (h : greedyRoute F I t d z = some w) :
    (greedy F I t d z).2 = n + d * stepScans F I + w.length + w.length * n := by
  induction d generalizing z w with
  | zero =>
    rw [greedyRoute] at h
    split at h
    · cases h
      simp [greedy]
    · contradiction
  | succ d ih =>
    simp only [greedyRoute] at h
    split at h
    · next ha =>
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [greedy, dite_eq_left ha, ih hw, List.length_cons, Nat.succ_mul]
      omega
    · contradiction

/-- Successful outputs incur the same two branch scans and write charges
as in `findPath_scan_bound`. -/
theorem find_exact {w : List (Fin n)} (h : findPath F I y y' t = some w) :
    ∃ a b ca cb, w = a ++ b.reverse ∧ BranchScans F I t y a ca ∧
      BranchScans F I t y' b cb ∧
      (find F I y y' t).2 = ca + cb + 2 * n + w.length + (w.length + 1) * n := by
  cases ha : greedyRoute F I t (hammingDist y t) y with
  | none => simp [findPath, ha] at h
  | some a =>
    cases hb : greedyRoute F I t (hammingDist y' t) y' with
    | none => simp [findPath, ha, hb] at h
    | some b =>
      have he : w = a ++ b.reverse := by simpa [findPath, ha, hb] using h.symm
      subst w
      refine ⟨a, b, _, _, rfl, (branchScans_of_success ha).1, (branchScans_of_success hb).1, ?_⟩
      simp only [find, greedy_eq, ha, greedy_exact ha, greedy_exact hb, List.length_append,
        List.length_reverse, Nat.add_mul, Nat.one_mul]
      omega

private theorem step_bound (hk : ∀ j ∈ I, (F j).vars.card ≤ k) :
    stepScans F I ≤ 2 * n + I.card * (1 + k) := by
  unfold stepScans
  apply Nat.add_le_add_left
  refine (sum_le_sum (fun j hj ↦ Nat.add_le_add_left (hk j hj) 1)).trans_eq ?_
  simp

private theorem two_branch_budget (hk : ∀ j ∈ I, (F j).vars.card ≤ k) :
    3 * n + 2 * (n + n * (stepScans F I + (1 + n))) ≤
      (13 + 2 * k) * n * (n + I.card) := by
  refine le_trans (b := 3 * n + 2 * (n + n * (2 * n + I.card * (1 + k) + (1 + n)))) ?_ ?_
  · have := step_bound hk
    gcongr
  · nlinarith [Nat.le_mul_self n]

/-- Scan bound for a single branch with at most one unit of fuel per coordinate. -/
theorem greedy_bound (hk : ∀ j ∈ I, (F j).vars.card ≤ k) (hd : d ≤ n) :
    (greedy F I t d z).1 = greedyRoute F I t d z ∧
      (greedy F I t d z).2 ≤ (13 + 2 * k) * n * (n + I.card) := by
  refine ⟨greedy_eq _ _ _ _ _, (greedy_cost _ _ _ _ _).trans (le_trans ?_ (two_branch_budget hk))⟩
  have := Nat.mul_le_mul_right (stepScans F I + (1 + n)) hd
  omega

/-- Lemma 7.5 scan bound on every input, including both ways to fail.
The exponent in the input dimensions is two for every width. -/
theorem find_bound (hk : ∀ j ∈ I, (F j).vars.card ≤ k) :
    (find F I y y' t).1 = findPath F I y y' t ∧
      (find F I y y' t).2 ≤ (13 + 2 * k) * n * (n + I.card) := by
  have h (x : Assignment n) :
      (greedy F I t (hammingDist x t) x).2 ≤ n + n * (stepScans F I + (1 + n)) := by
    refine (greedy_cost F I t _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
    simpa using hammingDist_le_card_fintype (x := x) (y := t)
  refine ⟨find_eq _ _ _ _ _, le_trans ?_ (two_branch_budget hk)⟩
  have hl := h y
  have hr := h y'
  dsimp only [find]
  split <;> dsimp only <;> omega

end

end Papers.arxiv_2611_05981.RouteCost
