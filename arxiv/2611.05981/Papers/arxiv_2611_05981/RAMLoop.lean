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

public import Papers.arxiv_2611_05981.RAMState

/-!
# Repair transitions with the linear matching search
-/

namespace Papers.arxiv_2611_05981.RepairRAM

public section

section

open Finset LocalRepair

variable {n m k b : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)} {s t : State F I x}

open RepairBFS

/-- Execute an iteration using the duplicate-preserving tree search and
the two breadth-first searches. Failure consumes the same scans. -/
@[expose] def advance (k b : ℕ) (s : State F I x) : Action F I x × ℕ :=
  match first s with
  | none => (.inl true, scan s)
  | some j =>
    let g := select s k b j
    match g.1 with
    | some p => (.inr (put s p), scan s + g.2)
    | none =>
      let a := attempt s.M j
      match a.1 with
      | some N => (.inr (rematch s j N), scan s + g.2 + a.2)
      | none => (.inl false, scan s + g.2 + a.2)

theorem advance_eq (k b : ℕ) (s : State F I x) :
    (advance k b s).1 = step (search b) s := by
  simp only [advance, step, search, select_eq, attempt_eq]
  cases first s with
  | none => rfl
  | some j =>
    dsimp only
    cases growTree s b j with
    | some p => rfl
    | none =>
      dsimp only
      cases s.M.augment j <;> rfl

/-- Word operations per input entry in one inspection. -/
@[expose] def stepFactor (k b : ℕ) :=
  256 + 16 * k + searchFactor k b + pairFactor k

theorem advance_le (hw : ∀ j, (F j).vars.card ≤ k) (hv : Valid s W k) (hc : Compact s.M)
    (b : ℕ) : (advance k b s).2 ≤ stepFactor k b * (n + m + 1) := by
  rw [stepFactor, add_mul, add_mul]
  have hs := scan_le hw hv
  unfold advance
  split
  · omega
  next j _ =>
    have hg := select_le hw s b j
    have ha := attempt_le hw hc j
    dsimp only
    split
    · omega
    · split <;> omega

/-- Stop on either terminal bit. The extra unit pays for exhausting the fuel. -/
@[expose] def repeatStep (k b : ℕ) : ℕ → State F I x → Option (State F I x) × ℕ
  | 0, _ => (none, 1)
  | a + 1, s =>
    let p := advance k b s
    match p.1 with
    | .inl true => (some s, p.2)
    | .inl false => (none, p.2)
    | .inr u =>
      let q := repeatStep k b a u
      (q.1, p.2 + q.2)

theorem repeatStep_eq (k b a : ℕ) (s : State F I x) :
    (repeatStep k b a s).1 = loop (search b) a s := by
  induction a generalizing s with
  | zero => rfl
  | succ a ih =>
    rw [repeatStep, loop]
    simp only [advance_eq]
    cases step (search b) s with
    | inl c => cases c <;> rfl
    | inr u => exact ih u

theorem repeatStep_le (hw : ∀ j, (F j).vars.card ≤ k) (hv : Valid s W k) (hc : Compact s.M)
    (hb : ∀ a : ℕ, a ≤ b ↔ (a : ℝ) ≤ Real.log k ^ 6) (a : ℕ) :
    (repeatStep k b a s).2 ≤ a * (stepFactor k b * (n + m + 1)) + 1 := by
  induction a generalizing s with
  | zero => simp [repeatStep]
  | succ a ih =>
    have h := advance_le hw hv hc b
    rw [repeatStep, Nat.succ_mul]
    dsimp only
    split
    · omega
    · omega
    next u he =>
      rw [advance_eq] at he
      have hm := step_spec (searches hb) hv
      rw [he] at hm
      have hu := ih (Move.valid hm hv) (compact_step hc he)
      omega

end

end

end Papers.arxiv_2611_05981.RepairRAM
