/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.Equality.BlindLabels
public import Papers.arxiv_2612_40165.Cube.Labels

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Colour classes of the elementary examples

Parity alternates on the six-cube. The two missing words have opposite
parities for the first projection and equal parities for the second.
-/

open Finset
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical.ConeSeven.ElementaryFive

open ElementaryData

/-- Parity of the six-bit vertex label. -/
def parity (s : Word 5) : Bool := s 0 ^^ s 1 ^^ s 2 ^^ s 3 ^^ s 4 ^^ s 5

theorem proper : Cube.ProperColoring parity := by
  intro s i
  fin_cases i <;> simp [parity, Cube.flip]

theorem parity_ne {s t : Word 5} (h : ∃ i, s i ≠ t i ∧ ∀ j, j ≠ i → s j = t j) :
    parity s ≠ parity t := by
  obtain ⟨i, hi, ho⟩ := h
  have he : t = Cube.flip s i := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [Cube.flip_same]
      cases hs : s i <;> cases ht : t i <;> simp_all
    · exact (ho _ hj).symm.trans (Cube.flip_other _ _ _ hj).symm
  rw [he, proper]
  simp

/-- The label with no selected bits. -/
def zeroWord : Word 5 := fun _ => false

theorem parity_class (a : Bool) :
    (univ.filter fun s : Word 5 => parity s = a).card = 32 := by
  have he := Cube.card_colors (k := 5) parity proper
  rw [← Fintype.card_subtype]
  cases a
  · exact he.1
  · exact he.2

variable (D : Data 5)

theorem excluded_pair (hd : 5 ≤ D.visible.card) (s : Word 5) :
    ¬ Fixed D.visible s ∅ ↔ s = zeroWord ∨ s = excluded D ∅ := by
  rw [failed_iff D ∅ hd]
  simp [Bool.exists_bool, funext_iff, zeroWord]

/-- The box model marks the selected sides by `true`. In the paper these
are the faces `xᵢ = 0`. Complement all six bits to pass between the two
conventions. -/
def paperWord (s : Word 5) : Word 5 := fun i => !(s i)

theorem paperWord_involution (s : Word 5) : paperWord (paperWord s) = s := by
  funext i
  simp [paperWord]

theorem paperWord_eq_iff (s t : Word 5) : paperWord s = t ↔ s = paperWord t :=
  ⟨fun h => (paperWord_involution s).symm.trans (congrArg paperWord h),
    fun h => (congrArg paperWord h).trans (paperWord_involution t)⟩

theorem paper_face_test (s : Word 5) (A : Finset (Index 5)) :
    Fixed D.visible (paperWord s) A ↔
      (∃ i ∈ D.visible, i ∉ A ∧ s i = false) ∧ (∃ j ∉ A, j ∉ D.visible ∨ s j = true) := by
  simp [Fixed, paperWord]

theorem paper_parity (s : Word 5) : parity (paperWord s) = parity s := by
  have h : ∀ a b c d e f : Bool,
      ((!a) ^^ (!b) ^^ (!c) ^^ (!d) ^^ (!e) ^^ (!f)) = (a ^^ b ^^ c ^^ d ^^ e ^^ f) := by
    decide
  exact h (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)

/-- The absent words of `P₄` in the paper's order are 111110 and 111111. -/
theorem four_missing_words (s : Word 5) :
    ¬ Fixed four.visible (paperWord s) ∅ ↔
      s = ![true, true, true, true, true, false] ∨ s = fun _ => true := by
  have h : paperWord (excluded four ∅) = ![true, true, true, true, true, false] := by
    funext i
    fin_cases i <;> decide
  have h₀ : paperWord zeroWord = (fun _ => true) := rfl
  rw [excluded_pair four (by decide), paperWord_eq_iff, paperWord_eq_iff, h, h₀, or_comm]

/-- The absent words of `P₅` in the paper's order are 000000 and 111111. -/
theorem five_missing_words (s : Word 5) :
    ¬ Fixed five.visible (paperWord s) ∅ ↔
      s = (fun _ => false) ∨ s = fun _ => true := by
  have h : paperWord (excluded five ∅) = (fun _ => false) := by
    funext i
    fin_cases i <;> decide
  have h₀ : paperWord zeroWord = (fun _ => true) := rfl
  rw [excluded_pair five (by decide), paperWord_eq_iff, paperWord_eq_iff, h, h₀, or_comm]

theorem parity_total (hd : 5 ≤ D.visible.card) (a : Bool) :
    Fintype.card {v : Label D // parity v.val = a} +
      (if false = a then 1 else 0) + (if parity (excluded D ∅) = a then 1 else 0) = 32 := by
  let U := univ.filter fun s : Word 5 => parity s = a
  let V := U.filter fun s => Fixed D.visible s ∅
  let T := U.filter fun s => ¬ Fixed D.visible s ∅
  let e : {v : Label D // parity v.val = a} ≃ ↥V :=
    { toFun := fun v => ⟨v.val.val, mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, v.property⟩, v.val.property⟩⟩
      invFun := fun s => ⟨⟨s.val, (mem_filter.mp s.property).2⟩,
        (mem_filter.mp (mem_filter.mp s.property).1).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : V.card + T.card = 32 := by
    unfold V T
    rw [card_filter_add_card_filter_not, parity_class]
  have ht : T = ({zeroWord, excluded D ∅} : Finset _).filter fun s => parity s = a := by
    ext s
    simp [T, U, excluded_pair D hd, and_comm]
  have hn : zeroWord ≠ excluded D ∅ := by
    obtain ⟨i, _, hi⟩ := excluded_nonzero D ∅ (by simp)
    exact fun he => by rw [← he] at hi; contradiction
  have hcount : T.card = (if false = a then 1 else 0) +
      (if parity (excluded D ∅) = a then 1 else 0) := by
    rw [ht, card_filter, sum_insert (by simpa using hn), sum_singleton]
    rfl
  rw [hcount] at he
  rw [Fintype.card_congr e, Fintype.card_coe, add_assoc]
  exact he

theorem four_excluded_parity : parity (excluded four ∅) = true := by
  simp [parity, excluded, four]

theorem five_excluded_parity : parity (excluded five ∅) = false := by
  simp [parity, excluded, five]

end Cubical.ConeSeven.ElementaryFive

end
end Papers.arxiv_2612_40165
