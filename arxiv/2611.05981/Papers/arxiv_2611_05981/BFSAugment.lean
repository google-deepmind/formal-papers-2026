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

public import Papers.arxiv_2611_05981.BFSFollow

/-!
# Linear word RAM clock for one shortest-path augmentation
-/

namespace Papers.arxiv_2611_05981.RepairBFS

public section

section

open Finset RepairAugment

variable {A B : Type*} [LinearOrder A] [LinearOrder B]
  {E : A → Finset B} {f : A → B} {U : Finset B} {I R : Finset A} {a b c : A}
  {p q : List (B ×ₗ A)} {l r s : List A} {L : List (List A)} {d t : ℕ}
  {z : Queue A} {g : B → List A}

variable [Fintype A] [Fintype B]

/-- Linear scans initialize the reverse table and marked arrays. Each row
pays for reading and ordering its neighbors and testing for a free one.
The final pass updates the matched edges in place. -/
@[expose] def measured (E : A → Finset B) (I : Finset A) (f : A → B) (l : List A) (a : A) :
    Option (A → B) × ℕ :=
  let U := I.image f
  let g := table E l
  let y := flood g I f (start E U l) I.card
  let h := follow E I f U y.1.history a
  let setup := 8 * Fintype.card B + 16 * Fintype.card A +
    8 * (l.map fun x ↦ (1 + (E x).card) ^ 2).sum
  (h.1.map (exchange f), setup + y.2 + h.2 + 6 * (h.1.getD []).length)

theorem measured_eq (hr : I ⊆ l.toFinset) (hi : Set.InjOn f ↑I) (ha : a ∈ l)
    (E : A → Finset B) :
    (measured E I f l a).1 = augment E I f a := by
  simp only [measured, follow_eq]
  exact congrArg (Option.map (exchange f)) (shortest_eq hr hi ha E)

omit [LinearOrder A] [LinearOrder B] [Fintype A] [Fintype B] in
theorem row_work (hw : ∀ a, (E a).card ≤ t) (l : List A) :
    (l.map fun x ↦ (1 + (E x).card) ^ 2).sum ≤ l.length * (1 + t) ^ 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, add_comm _ ((1 + t) ^ 2)]
    exact Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add_left (hw a) _) _) ih

omit [Fintype B] in
theorem reconstruction_le (hl : l.Nodup) (hw : ∀ a, (E a).card ≤ t) (I : Finset A)
    (f : A → B) (U : Finset B) (a : A) :
    let y := flood (table E l) I f (start E U l) I.card
    (follow E I f U y.1.history a).2 ≤
      1 + (4 + 4 * (1 + t) ^ 2) * (Fintype.card A + 1) + (t + 10) * Fintype.card A := by
  have hd := (Distinct.start hl E U).flood (table E l) I f I.card
  have he := layers_length (show (start E U l).earlier = [] from rfl) (table E l) I f I.card
  refine le_trans ((Nat.le_add_right _ _).trans (follow_le hw I f U _ a)) ?_
  unfold allowance
  rw [he]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.succ_le_succ (card_le_univ I))) _) (Nat.mul_le_mul_left _ hd.nodup.length_le_card)

/-- A bound per vertex on the two sides of the incidence graph. -/
@[expose] def factor (k : ℕ) := 64 + 16 * k + 12 * (1 + k) ^ 2

theorem measured_le (hl : l.Nodup) (hw : ∀ a, (E a).card ≤ t) (hr : I ⊆ l.toFinset)
    (hi : Set.InjOn f ↑I) (ha : a ∈ l) :
    (measured E I f l a).2 ≤ factor t * (Fintype.card A + Fintype.card B + 1) := by
  have he : ((firstPath E I f a).getD []).length ≤ Fintype.card A + 1 := by
    cases h : firstPath E I f a with
    | none => simp
    | some p => exact (firstPath_spec h).1.length_le.trans (Nat.succ_le_succ (card_le_univ I))
  have hh := (row_work hw l).trans (Nat.mul_le_mul_right _ hl.length_le_card)
  have hf := flood_le hl hw hi (I.image f)
  have hu := reconstruction_le hl hw I f (I.image f) a
  have hg := shortest_eq hr hi ha E
  unfold shortest at hg
  simp only [measured, follow_eq, hg, factor] at *
  nlinarith only [he, hh, hf, hu, Nat.zero_le (Fintype.card B),
    Nat.zero_le (Fintype.card A), Nat.zero_le (Fintype.card A * t), Nat.zero_le t,
    Nat.zero_le ((1 + t) ^ 2), Nat.zero_le (Fintype.card B * t),
    Nat.zero_le (Fintype.card B * (1 + t) ^ 2)]

end

end

end Papers.arxiv_2611_05981.RepairBFS
