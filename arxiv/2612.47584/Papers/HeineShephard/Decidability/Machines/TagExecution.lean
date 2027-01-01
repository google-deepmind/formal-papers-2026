/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Mathlib.Data.Vector.Basic
public import Papers.HeineShephard.Decidability.Machines.Words
public import Papers.HeineShephard.Decidability.Machines.Tracks

namespace Papers.HeineShephard

@[expose] public section TagExecution

/-!
# Exact finite tag executions

For a deterministic tag system, nonempty executions decrease the remaining
halting time. We also give a sufficient condition for a queue to drain.
-/

namespace Machines.Undecidability

/-- Every lawful tag step has a complete deletion block at its source. -/
theorem tagStep_width_le {α : Type*} {β : Nat} {output : α → List α}
    {before after : List α} (step : TagStep β output before after) :
    β ≤ before.length := by
  obtain ⟨stroke, rest, before_eq, _⟩ := step
  rw [before_eq, List.length_append, Stroke.length_letters]
  exact Nat.le_add_right β rest.length

/-- In a deterministic tag system, halting at a step source implies halting at its successor. -/
theorem tagHaltsFrom_after_step {α : Type*} {β : Nat} {output : α → List α}
    {before after : List α} (step : TagStep β output before after)
    (halts : TagHaltsFrom β output before) :
    TagHaltsFrom β output after := by
  cases halts with
  | stop short => exact False.elim (Nat.not_lt_of_ge (tagStep_width_le step) short)
  | step actual next_halts =>
      rw [tagStep_deterministic actual step] at next_halts
      exact next_halts

/-- A tag queue halts after exactly the indexed number of transitions. -/
def TagHaltsIn {α : Type*} (β : Nat) (output : α → List α) :
    Nat → List α → Prop
  | 0, queue => queue.length < β
  | steps + 1, queue =>
      ∃ next, TagStep β output queue next ∧ TagHaltsIn β output steps next

/-- Following one deterministic transition removes the first step of an indexed derivation. -/
theorem tagHaltsIn_after_step {α : Type*} {β : Nat} {output : α → List α}
    {steps : Nat} {before after : List α} (step : TagStep β output before after)
    (halts : TagHaltsIn β output (steps + 1) before) :
    TagHaltsIn β output steps after := by
  obtain ⟨next, actual, next_halts⟩ := halts
  rw [tagStep_deterministic actual step] at next_halts
  exact next_halts

/-- A nonempty deterministic execution strictly lowers an indexed halting time. -/
theorem tagHaltsIn_after_transGen {α : Type*} {β : Nat} {output : α → List α}
    {steps : Nat} {before after : List α}
    (reach : Relation.TransGen (TagStep β output) before after)
    (halts : TagHaltsIn β output steps before) :
    ∃ laterSteps, laterSteps < steps ∧ TagHaltsIn β output laterSteps after := by
  induction reach generalizing steps with
  | single step =>
      cases steps with
      | zero => exact False.elim (Nat.not_lt_of_ge (tagStep_width_le step) halts)
      | succ steps => exact ⟨steps, Nat.lt_succ_self _, tagHaltsIn_after_step step halts⟩
  | @tail middle after _reach step ih =>
      obtain ⟨middleSteps, middle_lt, middle_halts⟩ := ih halts
      cases middleSteps with
      | zero => exact False.elim (Nat.not_lt_of_ge (tagStep_width_le step) middle_halts)
      | succ middleSteps =>
          exact ⟨middleSteps, (Nat.lt_succ_self _).trans middle_lt,
            tagHaltsIn_after_step step middle_halts⟩

/-- The indexed and inductive definitions of finite tag halting coincide. -/
theorem tagHaltsFrom_iff_exists_tagHaltsIn {α : Type*} {β : Nat}
    {output : α → List α} {queue : List α} :
    TagHaltsFrom β output queue ↔ ∃ steps, TagHaltsIn β output steps queue := by
  constructor
  · intro halts
    induction halts with
    | stop short => exact ⟨0, short⟩
    | step transition _ ih =>
        obtain ⟨steps, later⟩ := ih
        exact ⟨steps + 1, ⟨_, transition, later⟩⟩
  · rintro ⟨steps, halts⟩
    induction steps generalizing queue with
    | zero => exact .stop halts
    | succ steps ih =>
        obtain ⟨next, transition, later⟩ := halts
        exact .step transition (ih later)

/-- A perpetually progressing predicate excludes finite tag halting. -/
theorem not_tagHaltsFrom_of_transGen_progress {α : Type*} {β : Nat}
    {output : α → List α} (invariant : List α → Prop)
    (progress : ∀ {queue}, invariant queue →
      ∃ next, invariant next ∧ Relation.TransGen (TagStep β output) queue next)
    {queue : List α} (holds : invariant queue) :
    ¬TagHaltsFrom β output queue := by
  rw [tagHaltsFrom_iff_exists_tagHaltsIn]
  rintro ⟨steps, halts⟩
  induction steps using Nat.strongRecOn generalizing queue with
  | ind steps ih =>
      obtain ⟨next, next_holds, reach⟩ := progress holds
      obtain ⟨laterSteps, later_lt, later_halts⟩ :=
        tagHaltsIn_after_transGen reach halts
      exact ih laterSteps later_lt next_holds later_halts

/-- A finite deterministic tag execution preserves and reflects eventual halting. -/
theorem tagHaltsFrom_after_reaches {α : Type*} {β : Nat} {output : α → List α}
    {before after : List α} (reach : TagReaches β output before after)
    (halts : TagHaltsFrom β output before) :
    TagHaltsFrom β output after := by
  induction reach with
  | refl => exact halts
  | tail _ step ih => exact tagHaltsFrom_after_step step ih

/-- The first `width` symbols of a sufficiently long word, with their exact length retained. -/
def frontVector {α : Type*} (width : Nat) (word : List α) (fits : width ≤ word.length) :
    List.Vector α width :=
  ⟨word.take width, by simp [Nat.min_eq_left fits]⟩

/-- Regard a nonempty fixed-length vector as one tag stroke. -/
def vectorStroke {α : Type*} {width : Nat} (width_pos : 0 < width)
    (block : List.Vector α width) : Stroke α width where
  head := block.toList.head (by
    intro empty
    have lengths := congrArg List.length empty
    rw [block.toList_length] at lengths
    simp at lengths
    omega)
  wake := block.toList.tail
  width := by
    rw [List.length_tail, block.toList_length]
    omega

@[simp]
theorem vectorStroke_letters {α : Type*} {width : Nat} (width_pos : 0 < width)
    (block : List.Vector α width) :
    (vectorStroke width_pos block).letters = block.toList := by
  obtain ⟨list, length_eq⟩ := block
  cases list with
  | nil => simp at length_eq; omega
  | cons _ _ => rfl

theorem vectorStroke_frontVector_head {α : Type*} (width : Nat) (width_pos : 0 < width)
    (word : List α) (fits : width ≤ word.length) :
    (vectorStroke width_pos (frontVector width word fits)).head =
      word.get ⟨0, width_pos.trans_le fits⟩ := by
  obtain ⟨width, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt width_pos)
  cases word with
  | nil => simp at fits
  | cons head tail => simp [vectorStroke, frontVector]

/-- The deterministic step from any queue containing a complete deletion block. -/
theorem tagStep_one {α : Type*} (width : Nat) (width_pos : 0 < width)
    (output : α → List α) (word : List α) (enough : width ≤ word.length) :
    TagStep width output word
      (word.drop width ++ output (word.get ⟨0, width_pos.trans_le enough⟩)) := by
  refine ⟨vectorStroke width_pos (frontVector width word enough), word.drop width, ?_, ?_⟩
  · rw [vectorStroke_letters]
    exact (List.take_append_drop width word).symm
  · rw [vectorStroke_frontVector_head]

/-- Execute one deterministic step from any queue containing a complete deletion block. -/
theorem tagReaches_one {α : Type*} (width : Nat) (width_pos : 0 < width)
    (output : α → List α) (word : List α) (enough : width ≤ word.length) :
    TagReaches width output word
      (word.drop width ++ output (word.get ⟨0, width_pos.trans_le enough⟩)) :=
  Relation.ReflTransGen.single (tagStep_one width width_pos output word enough)

/-- A finite execution followed by a terminating execution already terminates at its source. -/
theorem tagHaltsFrom_of_reaches {α : Type*} {width : Nat} {output : α → List α}
    {before after : List α} (reach : TagReaches width output before after)
    (halts : TagHaltsFrom width output after) :
    TagHaltsFrom width output before := by
  induction reach with
  | refl => exact halts
  | tail _ step ih => exact ih (.step step halts)

theorem tagHaltsFrom_iff_of_reaches {α : Type*} {β : Nat} {output : α → List α}
    {before after : List α} (reach : TagReaches β output before after) :
    TagHaltsFrom β output before ↔ TagHaltsFrom β output after :=
  ⟨tagHaltsFrom_after_reaches reach, tagHaltsFrom_of_reaches reach⟩

/-- Every letter at an index divisible by `stride` equals `letter`. -/
def ConstantAtMultiples {α : Type*} (stride : Nat) (letter : α) (word : List α) : Prop :=
  ∀ (index : Nat) (index_lt : index < word.length), stride ∣ index →
    word[index] = letter

theorem ConstantAtMultiples.drop {α : Type*} {stride : Nat} {letter : α}
    {word : List α} (clean : ConstantAtMultiples stride letter word)
    (offset : Nat) (offset_aligned : stride ∣ offset) :
    ConstantAtMultiples stride letter (word.drop offset) := by
  intro index index_lt index_aligned
  rw [List.getElem_drop]
  have source_lt : offset + index < word.length := by
    simp only [List.length_drop] at index_lt
    omega
  exact clean (offset + index) source_lt (Nat.dvd_add offset_aligned index_aligned)

theorem ConstantAtMultiples.of_dvd {α : Type*} {small large : Nat} {letter : α}
    {word : List α} (clean : ConstantAtMultiples small letter word)
    (divides : small ∣ large) :
    ConstantAtMultiples large letter word := by
  intro index index_lt index_aligned
  exact clean index index_lt (Nat.dvd_trans divides index_aligned)

/-- A queue drains if every possible head is one letter that emits only itself. -/
theorem tagHaltsFrom_of_constantAtMultiples {α : Type*} (width : Nat)
    (width_large : 2 ≤ width) (output : α → List α) (letter : α)
    (letter_output : output letter = [letter]) (word : List α)
    (clean : ConstantAtMultiples width letter word) :
    TagHaltsFrom width output word := by
  let rec drain (queue : List α) (queue_clean : ConstantAtMultiples width letter queue) :
      TagHaltsFrom width output queue := by
      by_cases short : queue.length < width
      · exact .stop short
      · have width_pos : 0 < width := by omega
        have enough : width ≤ queue.length := Nat.le_of_not_gt short
        have head : queue.get ⟨0, width_pos.trans_le enough⟩ = letter :=
          queue_clean 0 (width_pos.trans_le enough) (Nat.dvd_zero width)
        let next := queue.drop width ++ [letter]
        have next_clean : ConstantAtMultiples width letter next := by
          intro index index_lt index_aligned
          by_cases in_drop : index < (queue.drop width).length
          · rw [List.getElem_append_left in_drop]
            rw [List.getElem_drop]
            have source_lt : width + index < queue.length := by
              simp only [List.length_drop] at in_drop
              omega
            exact queue_clean (width + index) source_lt
              (Nat.dvd_add (Nat.dvd_refl width) index_aligned)
          · have at_last : index = (queue.drop width).length := by
              simp only [next, List.length_append, List.length_cons, List.length_nil] at index_lt
              omega
            subst index
            simp [next]
        have reach := tagReaches_one width width_pos output queue enough
        rw [head, letter_output] at reach
        exact tagHaltsFrom_of_reaches reach (drain next next_clean)
    termination_by queue.length
    decreasing_by
      simp only [List.length_append, List.length_drop, List.length_cons, List.length_nil]
      omega
  exact drain word clean

end Machines.Undecidability

end TagExecution

end Papers.HeineShephard
