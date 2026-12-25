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

public import Papers.arxiv_2612_40165.ConeSeven.QuadraticChambers

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Restarting the recurrence after its first zero

In the quadratic family, the central chain and the first two anchors
occupy consecutive positions on a single grid. We append the sum of the
other four anchors at the next grid point. A zero at an interior position
lets us compute the suffix without using the initial coordinate, which
need not stay bounded under normalization of the anchors.
-/

open Set Filter Topology Cubical.ConeSeven

noncomputable section

namespace Cubical.ConeSeven.AKN.Quadratic

variable {r : ℕ} {P : Params r} {s : Word r} {i : Fin r} {y : Y} {k : ℕ}

/-- Positions of the chain entries after the initial one and the first two anchors. -/
abbrev Slot (r : ℕ) := Fin (r + 2)

/-- Interior chain coordinates, then the first two anchors. -/
def slotAt (r k : ℕ) : Index r :=
  if hk : k < r then .inl (Fin.succ ⟨k, hk⟩) else if k = r then .inr 0 else .inr 1

@[simp] theorem slot_middle (i : Fin r) : slotAt r i.val = .inl i.succ := by
  simp [slotAt, i.isLt]

@[simp] theorem slot_first (r : ℕ) : slotAt r r = .inr 0 := by simp [slotAt]

@[simp] theorem slot_second (r : ℕ) : slotAt r (r + 1) = .inr 1 := by simp [slotAt]

/-- Inject the ordered grid into the full set of directions. -/
def slot (r : ℕ) : Slot r ↪ Index r where
  toFun j := slotAt r j.val
  inj' a b h := by
    apply Fin.ext
    change slotAt r a.val = slotAt r b.val at h
    unfold slotAt at h
    split_ifs at h <;> simp at h <;> omega

/-- Chain restarted with the vanishing entry at slot `i`. -/
def restart (P : Params r) (s : Word r) (i : Fin r) (z : Z) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    if h : i.val < k ∧ k < r then P.2 ⟨k, h.2⟩ ⬝ᵥ z -
      P.1 * signVal (s (.inl ⟨k, by omega⟩)) * restart P s i z k
    else 0

/-- Read the restarted chain followed by the three groups of anchor samples. -/
def suffix (P : Params r) (s : Word r) (i : Fin r) (z : Z) (k : ℕ) : ℝ :=
  if k < r then restart P s i z (k + 1)
  else if k = r then z 0 else if k = r + 1 then z 1 else lastFour z

theorem restart_eq (hi : value P s y (.inl i.succ) = 0) (hk : i.val ≤ k) (hkr : k < r) :
    restart P s i (tail y) (k + 1) = row P s y (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [restart, dite_eq_right (by omega)]
    exact hi.symm
  | succ k hk ih =>
    rw [restart, dite_eq_left ⟨by omega, hkr⟩, row_succ _ _ _ hkr, ih (by omega)]

theorem suffix_eq (hi : value P s y (.inl i.succ) = 0) (hk : i.val ≤ k) (hkr : k < r + 2) :
    suffix P s i (tail y) k = value P s y (slotAt r k) := by
  by_cases h : k < r
  · rw [suffix, ite_eq_left h, restart_eq hi hk h, slotAt, dite_eq_left h]
    rfl
  rcases (show k = r ∨ k = r + 1 by omega) with rfl | rfl <;> simp [suffix]

theorem suffix_nonneg (hy : Feasible P s y) (hi : value P s y (.inl i.succ) = 0)
    (hk : i.val ≤ k) (hkr : k ≤ r + 2) : 0 ≤ suffix P s i (tail y) k := by
  rcases hkr.eq_or_lt with he | hl
  · rw [he]
    simp only [suffix, show ¬r + 2 < r by omega, show r + 2 ≠ r by omega,
      show r + 2 ≠ r + 1 by omega, lastFour]
    exact add_nonneg (add_nonneg (add_nonneg (hy.2 (.inr 2)) (hy.2 (.inr 3)))
      (hy.2 (.inr 4))) (hy.2 (.inr 5))
  rw [suffix_eq hi hk hl]
  exact hy.2 _

/-- Limiting values are consecutive samples of a single quadratic. -/
theorem suffix_base (s : Word r) (i : Fin r) (z : Z) (hk : i.val < k) (hkr : k ≤ r + 2) :
    suffix (base r) s i z k = quad z (node r (k + 1)) := by
  by_cases h : k < r
  · rw [suffix, ite_eq_left h, restart, dite_eq_left ⟨hk, h⟩]
    simp [base, quadratic_dot, location]
  rcases (show k = r ∨ k = r + 1 ∨ k = r + 2 by omega) with rfl | rfl | rfl <;>
    simp [suffix]

theorem continuous_restart (s : Word r) (i : Fin r) (k : ℕ) :
    Continuous (fun q : Params r × Z => restart q.1 s i q.2 k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    by_cases h : i.val < k ∧ k < r
    · simp only [restart, dite_eq_left h, dotProduct]
      fun_prop
    simp only [restart, dite_eq_right h]
    exact continuous_const

theorem continuous_suffix (s : Word r) (i : Fin r) (k : ℕ) :
    Continuous (fun q : Params r × Z => suffix q.1 s i q.2 k) := by
  by_cases h : k < r
  · simp only [suffix, ite_eq_left h]
    exact continuous_restart _ _ _
  simp only [suffix, ite_eq_right h, lastFour]
  split_ifs <;> fun_prop

end Cubical.ConeSeven.AKN.Quadratic

end
end Papers.arxiv_2612_40165
