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

public import Papers.arxiv_2611_05981.RepairLoop

/-!
# Charging the actual repair loop for clause scans and search calls
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

/-- A cost for one search at a specified state and occurrence. -/
abbrev Charge (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) :=
  State F I x → Fin m → ℕ

variable (f : Search F I x) (tree pair : Charge F I x)

/-- Inspect the `m` candidates for the first pending clause. Charge for a tree
search only at a selected occurrence and for a pair augmentation only if no
tree is returned. A failed augmentation is charged as well. -/
@[expose] def measuredStep (s : State F I x) : Action F I x × ℕ :=
  match first s with
  | none => (.inl true, m)
  | some j =>
    match f s j with
    | some p => (.inr (put s p), m + tree s j)
    | none =>
      match s.M.augment j with
      | some N => (.inr (rematch s j N), m + tree s j + pair s j)
      | none => (.inl false, m + tree s j + pair s j)

/-- Follow the actual transitions and accumulate the charges. -/
@[expose] def measuredLoop : ℕ → State F I x → Option (State F I x) × ℕ
  | 0, _ => (none, 0)
  | a + 1, s =>
    let p := measuredStep f tree pair s
    match p.1 with
    | .inl true => (some s, p.2)
    | .inl false => (none, p.2)
    | .inr t =>
      let q := measuredLoop a t
      (q.1, p.2 + q.2)

theorem measuredStep_result (s : State F I x) :
    (measuredStep f tree pair s).1 = step f s := by
  unfold measuredStep step
  cases first s with
  | none => rfl
  | some j =>
    dsimp only
    cases f s j with
    | some p => rfl
    | none =>
      dsimp only
      cases s.M.augment j <;> rfl

theorem measuredLoop_result (a : ℕ) (s : State F I x) :
    (measuredLoop f tree pair a s).1 = loop f a s := by
  induction a generalizing s with
  | zero => rfl
  | succ a ih =>
    rw [measuredLoop, loop]
    dsimp only
    rw [measuredStep_result]
    cases step f s with
    | inl b => cases b <;> rfl
    | inr t => exact ih t

variable {tree pair} {A B : ℕ}

/-- The estimate is independent of whether the final state is successful. -/
theorem measuredLoop_bound (ht : ∀ s j, tree s j ≤ A) (hp : ∀ s j, pair s j ≤ B)
    (a : ℕ) (s : State F I x) :
    (measuredLoop f tree pair a s).2 ≤ a * (m + A + B) := by
  have hs (u : State F I x) : (measuredStep f tree pair u).2 ≤ m + A + B := by
    unfold measuredStep
    cases first u with
    | none => dsimp only; omega
    | some j =>
      have := ht u j
      have := hp u j
      simp only
      split
      · dsimp only
        omega
      · split <;> dsimp only <;> omega
  induction a generalizing s with
  | zero => simp [measuredLoop]
  | succ a ih =>
    rw [measuredLoop, Nat.succ_mul, add_comm]
    dsimp only
    split
    · exact le_trans (hs s) (Nat.le_add_right _ _)
    · exact le_trans (hs s) (Nat.le_add_right _ _)
    · exact Nat.add_le_add (hs s) (ih _)

end

end

end Papers.arxiv_2611_05981.LocalRepair
