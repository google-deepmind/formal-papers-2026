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

public import Papers.arxiv_2611_05981.TimeMove

/-!
# Forward simulation and forest size on all execution traces
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open LocalRepair

variable {n m : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}

/-- Leave terminated calls in place. -/
@[expose] def tick (b : ℕ) (c : Cursor F I x) : Cursor F I x :=
  c.bind fun u ↦ if u.1 then some u else inspect b u.2

/-- On fuel exhaustion an incomplete call reports failure. -/
@[expose] def finish (c : Cursor F I x) : Option (State F I x) :=
  c.bind fun u ↦ if u.1 then some u.2 else none

theorem loop_eq (s : State F I x) (b r : ℕ) :
    finish ((tick b)^[r] (some (false, s))) = loop (search b) r s := by
  induction r generalizing s with
  | zero => rw [loop]; rfl
  | succ r ih =>
    rw [loop, Function.iterate_succ_apply]
    change finish ((tick b)^[r] (inspect b s)) = _
    unfold inspect
    cases step (search b) s with
    | inl v =>
      cases v
      · change finish ((tick b)^[r] (none : Cursor F I x)) = none
        rw [Function.iterate_fixed (show tick b (none : Cursor F I x) = none from rfl)]
        rfl
      · change finish ((tick b)^[r] (some (true, s))) = some s
        rw [Function.iterate_fixed (show tick b (some (true, s)) = _ from rfl)]
        rfl
    | inr u => exact ih u

/-- Number of surviving forcing trees, including in an unfinished state. -/
@[expose] def forestSize : Cursor F I x → ℕ
  | none => 0
  | some (_, s) => s.forest.card

theorem inspect_size (s : State F I x) (b : ℕ) :
    forestSize (inspect b s) ≤ s.forest.card + 1 := by
  unfold inspect step
  cases first s with
  | none => exact Nat.le_succ _
  | some j =>
    dsimp only
    cases search b s j with
    | some p =>
      change (put s p).forest.card ≤ _
      unfold put
      split
      · simp only [card_cons, le_refl]
      · exact Nat.le_succ _
    | none =>
      dsimp only
      cases s.M.augment j with
      | some N =>
        change (rematch s j N).forest.card ≤ _
        exact (card_filter_le ..).trans (Nat.le_succ _)
      | none => exact Nat.zero_le _

theorem tick_size (b : ℕ) (c : Cursor F I x) :
    forestSize (tick b c) ≤ forestSize c + 1 := by
  rcases c with _ | ⟨v, s⟩
  · exact Nat.zero_le _
  · cases v
    · exact inspect_size _ _
    · exact Nat.le_succ _

theorem forest_size (b r : ℕ) (W : Finset (Fin n)) :
    forestSize ((tick b)^[r] (some (false, initial F I x W))) ≤ r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact (tick_size _ _).trans (Nat.succ_le_succ ih)

end

end

end Papers.arxiv_2611_05981.Time
