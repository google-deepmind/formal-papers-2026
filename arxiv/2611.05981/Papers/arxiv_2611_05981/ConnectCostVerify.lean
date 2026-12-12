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
import Mathlib.Tactic.Ring

/-!
# Verification work on arbitrary candidates

An unsuccessful assignment check stops the path scan. A missing or overlong
candidate never reaches verification. The count charges coordinate copies
and comparisons, one clause header per occurrence and all literal reads.
The list length guard itself is outside this scan count.
-/

namespace Papers.arxiv_2611_05981.ConnectCost

public section

open Finset Augmentation Spread BooleanFunction ConnectAlgorithm

variable {n k m b t : ℕ}

/-- Check a path using the original draw. -/
@[expose] def verify (d : FormulaDraw n k m) (τ : Assignment n) :
    Assignment n → List (Fin n) → Bool × ℕ
  | σ, [] =>
    let h := scan (bag d) none σ
    (decide (h.1 = 0 ∧ σ = τ), h.2 + n)
  | σ, i :: w =>
    let h := scan (bag d) none σ
    if h.1 = 0 then
      let q := verify d τ (flipCoord i σ) w
      (q.1, h.2 + n + q.2)
    else (false, h.2)

theorem verify_eq (d : FormulaDraw n k m) (σ τ : Assignment n) (w : List (Fin n)) :
    (verify d τ σ w).1 = verifyPath (drawFormula d) τ σ w := by
  apply Bool.eq_iff_iff.mpr
  rw [verifyPath_iff]
  induction w generalizing σ with
  | nil =>
    simp only [verify, decide_eq_true_eq, scan_bag]
    constructor
    · rintro ⟨hs, rfl⟩
      exact .nil hs
    · intro h
      cases h with
      | nil hs => exact ⟨hs, rfl⟩
  | cons i w ih =>
    simp only [verify, scan_bag]
    split
    · next h =>
      rw [ih]
      constructor
      · exact .cons i h
      · intro hp
        cases hp with
        | cons _ _ hp => exact hp
    · next h =>
      simp only [Bool.false_eq_true, false_iff]
      exact fun hp ↦ h hp.start

theorem verify_cost (d : FormulaDraw n k m) (σ τ : Assignment n) (w : List (Fin n)) :
    (verify d τ σ w).2 ≤ (w.length + 1) * (m * (1 + k) + n) := by
  induction w generalizing σ with
  | nil => simp [verify, scan_cost, bag_length]
  | cons i w ih =>
    rw [verify, List.length_cons, Nat.succ_mul]
    split
    · simp only [scan_cost, bag_length, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, one_mul]
      have := ih (flipCoord i σ)
      omega
    · simp only [scan_cost, bag_length, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, one_mul]
      omega

/-- Verify a candidate only after both guards have passed. -/
@[expose] def finish (d : FormulaDraw n k m) (σ τ : Assignment n) (L : ℕ) :
    Option (List (Fin n)) → Option (List (Fin n)) × ℕ
  | none => (none, 0)
  | some w =>
    if w.length ≤ L then
      let q := verify d τ σ w
      (if q.1 then some w else none, q.2)
    else (none, 0)

theorem finish_eq (d : FormulaDraw n k m) (σ τ : Assignment n) (L : ℕ)
    (w : Option (List (Fin n))) :
    (finish d σ τ L w).1 = w.bind fun p ↦
      if p.length ≤ L ∧ verifyPath (drawFormula d) τ σ p then some p else none := by
  cases w with
  | none => rfl
  | some p =>
    by_cases h : p.length ≤ L <;> simp [finish, h, verify_eq]

theorem finish_cost (d : FormulaDraw n k m) (σ τ : Assignment n) (L : ℕ)
    (w : Option (List (Fin n))) :
    (finish d σ τ L w).2 ≤ (L + 1) * (m * (1 + k) + n) := by
  cases w with
  | none => exact Nat.zero_le _
  | some p =>
    rw [finish]
    split
    · next h => exact (verify_cost d σ τ p).trans (Nat.mul_le_mul_right _ (by omega))
    · exact Nat.zero_le _

end

end Papers.arxiv_2611_05981.ConnectCost
