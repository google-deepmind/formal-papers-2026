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

public import Papers.arxiv_2611_05981.BFSBound

/-!
# Counting the reconstruction scans without copying path prefixes
-/

namespace Papers.arxiv_2611_05981.RepairBFS

public section

section

open Finset RepairAugment

variable {A B : Type*} [LinearOrder A] [LinearOrder B]
  {E : A → Finset B} {f : A → B} {U : Finset B} {I R : Finset A} {a b c : A}
  {p q : List (B ×ₗ A)} {l r s : List A} {L : List (List A)} {d t : ℕ}
  {z : Queue A} {g : B → List A}

/-- Count the membership scan at every layer, the comparisons for the next
edge, and the final scan of a scope. Path construction uses list links. -/
@[expose] def follow (E : A → Finset B) (I : Finset A) (f : A → B) (U : Finset B) :
    List (List A) → A → Option (List (B ×ₗ A)) × ℕ
  | [], _ => (none, 1)
  | l :: L, a =>
    let base := 4 + 2 * l.length
    if a ∈ l then
      match L with
      | [] => (lastStep E U a, base + 4 * (1 + (E a).card) ^ 2)
      | r :: _ =>
        let work := base + ((E a).card + 8) * r.length
        match pick E I f a r with
        | none => (none, work)
        | some b =>
          let y := follow E I f U L b
          (y.1.map (toLex (f b, a) :: ·), work + y.2)
    else
      let y := follow E I f U L a
      (y.1, base + y.2)

theorem follow_eq (E : A → Finset B) (I : Finset A) (f : A → B) (U : Finset B)
    (L : List (List A)) (a : A) :
    (follow E I f U L a).1 = route E I f U L a := by
  induction L generalizing a with
  | nil => rfl
  | cons l L ih =>
    rw [follow.eq_def, route.eq_def]
    by_cases h : a ∈ l
    · cases L with
      | nil => simp [h]
      | cons r L =>
        cases he : pick E I f a r <;> simp [h, ih, he]
    · simp [h, ih]

/-- Allow for the next-neighbor scan of the head list by the caller. -/
@[expose] def extra (k : ℕ) (L : List (List A)) := (k + 8) * (L.headD []).length

/-- A per-layer and a per-vertex budget for all of reconstruction. -/
@[expose] def allowance (k : ℕ) (L : List (List A)) :=
  1 + (4 + 4 * (1 + k) ^ 2) * L.length + (k + 10) * L.flatten.length

omit [LinearOrder A] in
theorem allowance_cons (k : ℕ) (l : List A) (L : List (List A)) :
    allowance k (l :: L) =
      4 + 2 * l.length + 4 * (1 + k) ^ 2 + extra k (l :: L) + allowance k L := by
  simp only [allowance, extra, List.headD_cons, List.length_cons, List.flatten_cons,
    List.length_append]
  ring

theorem follow_le (hw : ∀ a, (E a).card ≤ t) (I : Finset A) (f : A → B) (U : Finset B)
    (L : List (List A)) (a : A) :
    (follow E I f U L a).2 + extra t L ≤ allowance t L := by
  induction L generalizing a with
  | nil => simp [follow, extra, allowance]
  | cons l L ih =>
    rw [allowance_cons, follow.eq_def]
    by_cases h : a ∈ l
    · cases L with
      | nil =>
        simp only [h, ↓reduceIte]
        have he := Nat.pow_le_pow_left (Nat.add_le_add_left (hw a) 1) 2
        omega
      | cons r L =>
        have hh : ((E a).card + 8) * r.length ≤ extra t (r :: L) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_right (hw a) 8)
        cases he : pick E I f a r with
        | none =>
          simp only [h, ↓reduceIte, he]
          have := ih a
          omega
        | some b =>
          simp only [h, ↓reduceIte, he]
          have := ih b
          omega
    · simp only [h, ↓reduceIte]
      have := ih a
      omega

end

end

end Papers.arxiv_2611_05981.RepairBFS
