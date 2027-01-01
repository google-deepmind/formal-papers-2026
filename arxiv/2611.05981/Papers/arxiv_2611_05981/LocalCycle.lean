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

public import Papers.arxiv_2611_05981.LocalSearch

/-!
# Iteration and the invariant on intermediate list lengths
-/

namespace Papers.arxiv_2611_05981.LocalTime

public section

noncomputable section

open Finset Time Looseness

variable {n m b t : ℕ} {F : Formula n m} {x : Assignment n}
  {v : Fin n} {d : Plan n m}

/-- A failed or finished call stays in place. -/
@[expose] def tick (F : Formula n m) (x : Assignment n) (b : ℕ) :
    Option (Plan n m) → Option (Plan n m)
  | none => none
  | some d =>
    match pending F x (build F) d with
    | none => some d
    | some (_, c) => extend F x (build F) b d c

/-- Test completeness before returning the accumulated flip order. -/
@[expose] def finish (F : Formula n m) (x : Assignment n) :
    Option (Plan n m) → Option (List (Fin n))
  | none => none
  | some d => if (pending F x (build F) d).isNone then some d.flips else none

theorem iterate_eq (F : Formula n m) (x : Assignment n) (b t : ℕ) (d : Plan n m) :
    finish F x ((tick F x b)^[t] (some d)) =
      (explore F x (build F) b t d).map Plan.flips := by
  induction t generalizing d with
  | zero =>
    rw [Function.iterate_zero_apply, finish, explore]
    split <;> rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, explore]
    cases he : pending F x (build F) d with
    | none =>
      have h0 : tick F x b (some d) = some d := by simp [tick, he]
      rw [h0, Function.iterate_fixed h0]
      simp [finish, he]
    | some z =>
      obtain ⟨p, c⟩ := z
      simp only [tick, he]
      cases extend F x (build F) b d c with
      | none =>
        rw [Function.iterate_fixed (show tick F x b none = none from rfl)]
        rfl
      | some e => exact ih e

theorem ready_iterate (he : (tick F x b)^[t] (some (base m v)) = some d) :
    Ready F x v b t d := by
  induction t generalizing d with
  | zero =>
    rw [Function.iterate_zero_apply, Option.some.injEq] at he
    subst d
    exact Ready.start ..
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at he
    cases ha : (tick F x b)^[t] (some (base m v)) with
    | none => simp [ha, tick] at he
    | some e =>
      have h := ih ha
      rw [ha, tick] at he
      cases hp : pending F x (build F) e with
      | none =>
        simp only [hp, Option.some.injEq] at he
        subst d
        exact ⟨h.script, h.root, h.clean, h.size.trans
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) 1)⟩
      | some z =>
        obtain ⟨p, c⟩ := z
        rw [hp] at he
        exact h.advance hp he

end

end

end Papers.arxiv_2611_05981.LocalTime
