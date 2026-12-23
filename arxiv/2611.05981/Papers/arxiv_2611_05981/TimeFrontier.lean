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

public import Papers.arxiv_2611_05981.TimeTreeStep

/-!
# Breadth-first simulation of bounded forcing tree search
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open LocalRepair

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}

/-- Expand every current candidate, keeping all distinct resulting codes. -/
@[expose] def advance (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n)
    (s : Finset (TreeCode n m)) :=
  s.biUnion (extensions F I x)

theorem extensions_card (hw : ∀ j, (F j).vars.card ≤ k) (t : TreeCode n m) :
    (extensions F I x t).card ≤ k + 1 := by
  unfold extensions
  split
  · exact card_image_le.trans
      ((card_le_card sdiff_subset).trans ((hw _).trans (Nat.le_succ _)))
  · simp

theorem advance_card (hw : ∀ j, (F j).vars.card ≤ k) (s : Finset (TreeCode n m)) :
    (advance F I x s).card ≤ s.card * (k + 1) := by
  refine card_biUnion_le.trans ((sum_le_sum (fun t _ ↦ extensions_card hw t)).trans ?_)
  simp

theorem frontier_card (hw : ∀ j, (F j).vars.card ≤ k) (t : TreeCode n m) (r : ℕ) :
    ((advance F I x)^[r] {t}).card ≤ (k + 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    exact (advance_card hw _).trans (Nat.mul_le_mul_right _ ih)

theorem extensions_grow (t : TreeCode n m) (r : ℕ) :
    growFrom F I x (r + 1) t =
      (extensions F I x t).biUnion (growFrom F I x r) := by
  by_cases h : (TreeCode.todo F I x t).Nonempty
  · rw [growFrom, extensions, dite_eq_left h, dite_eq_left h]
    ext u
    simp only [mem_biUnion, mem_image]
    constructor
    · rintro ⟨a, ha, hu⟩
      exact ⟨_, ⟨a, ha, rfl⟩, hu⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, hu⟩
      exact ⟨a, ha, hu⟩
  · rw [growFrom, extensions, dite_eq_right h, dite_eq_right h]
    cases r <;> simp [growFrom, h]

theorem all_frontiers (s : Finset (TreeCode n m)) (r : ℕ) :
    s.biUnion (growFrom F I x r) =
      ((advance F I x)^[r] s).filter (fun t ↦ ¬(TreeCode.todo F I x t).Nonempty) := by
  induction r generalizing s with
  | zero =>
    ext u
    simp only [Function.iterate_zero_apply, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨a, ha, hu⟩
      rw [growFrom] at hu
      split at hu
      · contradiction
      · next h =>
        obtain rfl := mem_singleton.mp hu
        exact ⟨ha, h⟩
    · rintro ⟨hu, h⟩
      exact ⟨u, hu, by rw [growFrom, ite_eq_right h]; exact mem_singleton_self u⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply, ← ih]
    ext u
    simp only [advance, mem_biUnion, extensions_grow]
    constructor
    · rintro ⟨t, ht, v, hv, he⟩
      exact ⟨v, ⟨t, ht, hv⟩, he⟩
    · rintro ⟨v, ⟨t, ht, hv⟩, he⟩
      exact ⟨t, ht, v, hv, he⟩

theorem frontier_eq (t : TreeCode n m) (r : ℕ) :
    ((advance F I x)^[r] {t}).filter (fun a ↦ ¬(TreeCode.todo F I x a).Nonempty) =
      growFrom F I x r t := by
  rw [← all_frontiers]
  simp

end

end

end Papers.arxiv_2611_05981.Time
