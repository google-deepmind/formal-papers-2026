module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Two Ladder Families of Facets of the Holographic Entropy Cone",
Hexagon 2612.05294v1 (2026), https://hexagonmath.org/2612.05294v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/hec-ladder-facets/tree/f0c88645a68632d08205919476f2792d7a343a85
-/

public import Papers.hec_ladder_facets.K24Metric
public import Papers.hec_ladder_facets.LadderCommon

/-!
# Family3Ladder1

Part of the Lean 4 formalization of `other/hec-ladder-facets` (Hexagon `2612.05294v1`).
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

universe u

/-! ## 1. Closed-Form Definitions and Exact Term Structure (`N = 6 + k`) -/

/-- Auxiliary definition `nA3` in `Family3Ladder1`. -/
def nA3 (k : Nat) : Nat := (k + 2) / 3
/-- Auxiliary definition `nB3` in `Family3Ladder1`. -/
def nB3 (k : Nat) : Nat := (k + 1) / 3
/-- Auxiliary definition `nC3` in `Family3Ladder1`. -/
def nC3 (k : Nat) : Nat := k / 3

theorem nA3_add_nB3_add_nC3 (k : Nat) : nA3 k + nB3 k + nC3 k = k := by
  unfold nA3 nB3 nC3; omega

/-- Maps each party in `Fin (6 + k + 1)` to its 3-ladder role:
    `0..5` = base `1..6`, `6` = `A`-ladder, `7` = `B`-ladder, `8` = `C`-ladder, `9` = purifier `O`. -/
def partyRole3 (k : Nat) (p : Fin (6 + k + 1)) : Fin 10 :=
  if h6 : p.val < 6 then ⟨p.val, by omega⟩
  else if p.val < 6 + k then
    if (p.val - 6) % 3 == 0 then ⟨6, by decide⟩
    else if (p.val - 6) % 3 == 1 then ⟨7, by decide⟩
    else ⟨8, by decide⟩
  else ⟨9, by decide⟩

/-- Auxiliary definition `isALadGe3` in `Family3Ladder1`. -/
def isALadGe3 (k t : Nat) (p : Fin (6 + k + 1)) : Bool :=
  decide (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 3 = 0 ∧ t ≤ (p.val - 6) / 3)

/-- Auxiliary definition `isBLadLt3` in `Family3Ladder1`. -/
def isBLadLt3 (k t : Nat) (p : Fin (6 + k + 1)) : Bool :=
  decide (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 3 = 1 ∧ (p.val - 6) / 3 < t)

/-- Auxiliary definition `isCLadGe3` in `Family3Ladder1`. -/
def isCLadGe3 (k t : Nat) (p : Fin (6 + k + 1)) : Bool :=
  decide (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 3 = 2 ∧ t ≤ (p.val - 6) / 3)

/-- Auxiliary definition `isZRem3` in `Family3Ladder1`. -/
def isZRem3 (k t : Nat) (p : Fin (6 + k + 1)) : Bool :=
  (p.val == 4) || (p.val == 5) || isALadGe3 k t p || isCLadGe3 k t p

/-- Auxiliary definition `isBPre3` in `Family3Ladder1`. -/
def isBPre3 (k t : Nat) (p : Fin (6 + k + 1)) : Bool :=
  (p.val == 1) || isBLadLt3 k t p

/-- Auxiliary definition `isA3` in `Family3Ladder1`. -/
def isA3 (k : Nat) (p : Fin (6 + k + 1)) : Bool :=
  (p.val == 0) || isALadGe3 k 0 p

/-- Auxiliary definition `isB3` in `Family3Ladder1`. -/
def isB3 (k : Nat) (p : Fin (6 + k + 1)) : Bool :=
  (p.val == 1) || isBLadLt3 k (nB3 k) p

/-- Auxiliary definition `isC3` in `Family3Ladder1`. -/
def isC3 (k : Nat) (p : Fin (6 + k + 1)) : Bool :=
  (p.val == 2) || isCLadGe3 k 0 p

/-- Auxiliary definition `w3BaseL` in `Family3Ladder1`. -/
def w3BaseL (i : Fin 10) : Nat :=
  if i.val == 5 then 2 else 1

/-- Auxiliary definition `sub3BaseL` in `Family3Ladder1`. -/
def sub3BaseL (k : Nat) (i : Fin 10) (p : Fin (6 + k + 1)) : Bool :=
  match i.val with
  | 0 => (p.val == 0) || isZRem3 k 0 p
  | 1 => (p.val == 1) || isZRem3 k 0 p
  | 2 => (p.val == 2) || isZRem3 k 0 p
  | 3 => (p.val == 3) || isZRem3 k 0 p
  | 4 => isC3 k p || (p.val == 3)
  | 5 => isA3 k p || isB3 k p || (p.val == 4)
  | 6 => isA3 k p || isB3 k p || isC3 k p || (p.val == 5)
  | 7 => isA3 k p || isB3 k p || (p.val == 3) || (p.val == 5)
  | 8 => isA3 k p || isC3 k p || (p.val == 3) || (p.val == 5)
  | _ => isB3 k p || isC3 k p || (p.val == 3) || (p.val == 5)

/-- Auxiliary definition `w3BaseR` in `Family3Ladder1`. -/
def w3BaseR (j : Fin 12) : Nat :=
  if j.val == 0 || j.val == 8 then 2 else 1

/-- Auxiliary definition `sub3BaseR` in `Family3Ladder1`. -/
def sub3BaseR (k : Nat) (j : Fin 12) (p : Fin (6 + k + 1)) : Bool :=
  match j.val with
  | 0 => isZRem3 k 0 p
  | 1 => isA3 k p
  | 2 => isB3 k p
  | 3 => isC3 k p
  | 4 => p.val == 3
  | 5 => isA3 k p || (p.val == 4)
  | 6 => isB3 k p || (p.val == 4)
  | 7 => isA3 k p || isB3 k p || (p.val == 5)
  | 8 => isC3 k p || (p.val == 3) || (p.val == 5)
  | 9 => isA3 k p || isB3 k p || isC3 k p || (p.val == 3) || (p.val == 5)
  | 10 => isA3 k p || isB3 k p || isC3 k p || (p.val == 4) || (p.val == 5)
  | _ => isA3 k p || isB3 k p || (p.val == 3) || (p.val == 4) || (p.val == 5)

/-- Auxiliary definition `sub3StepAL` in `Family3Ladder1`. -/
def sub3StepAL (k : Nat) (t : Fin (nA3 k)) (p : Fin (6 + k + 1)) : Bool :=
  (p.val == 4) || (p.val == 5) || isALadGe3 k (t.val + 1) p || isBPre3 k t.val p || isC3 k p || (p.val == 3)

/-- Auxiliary definition `sub3StepBL` in `Family3Ladder1`. -/
def sub3StepBL (k : Nat) (t : Fin (nB3 k)) (p : Fin (6 + k + 1)) : Bool :=
  isZRem3 k (t.val + 1) p || isBPre3 k (t.val + 1) p

/-- Auxiliary definition `sub3StepCL` in `Family3Ladder1`. -/
def sub3StepCL (k : Nat) (t : Fin (nC3 k)) (p : Fin (6 + k + 1)) : Bool :=
  (p.val == 4) || (p.val == 5) || isA3 k p || isBPre3 k t.val p || isCLadGe3 k (t.val + 1) p || (p.val == 3)

/-- Auxiliary definition `sub3StepAR` in `Family3Ladder1`. -/
def sub3StepAR (k : Nat) (t : Fin (nA3 k)) (p : Fin (6 + k + 1)) : Bool :=
  (p.val == 4) || (p.val == 5) || isALadGe3 k t.val p || isBPre3 k t.val p || isC3 k p || (p.val == 3)

/-- Auxiliary definition `sub3StepBR` in `Family3Ladder1`. -/
def sub3StepBR (k : Nat) (t : Fin (nB3 k)) (p : Fin (6 + k + 1)) : Bool :=
  isZRem3 k (t.val + 1) p || isBPre3 k t.val p

/-- Auxiliary definition `sub3StepCR` in `Family3Ladder1`. -/
def sub3StepCR (k : Nat) (t : Fin (nC3 k)) (p : Fin (6 + k + 1)) : Bool :=
  (p.val == 4) || (p.val == 5) || isA3 k p || isBPre3 k t.val p || isCLadGe3 k t.val p || (p.val == 3)

/-- Auxiliary definition `termsL3` in `Family3Ladder1`. -/
def termsL3 (k : Nat) : List (Nat × (Fin (6 + k + 1) → Bool)) :=
  listOfFin 10 (fun i => (w3BaseL i, sub3BaseL k i)) ++
  listOfFin (nA3 k) (fun t => (1, sub3StepAL k t)) ++
  listOfFin (nB3 k) (fun t => (1, sub3StepBL k t)) ++
  listOfFin (nC3 k) (fun t => (1, sub3StepCL k t))

/-- Auxiliary definition `termsR3` in `Family3Ladder1`. -/
def termsR3 (k : Nat) : List (Nat × (Fin (6 + k + 1) → Bool)) :=
  listOfFin 12 (fun j => (w3BaseR j, sub3BaseR k j)) ++
  listOfFin (nA3 k) (fun t => (1, sub3StepAR k t)) ++
  listOfFin (nB3 k) (fun t => (1, sub3StepBR k t)) ++
  listOfFin (nC3 k) (fun t => (1, sub3StepCR k t))

/-- Auxiliary definition `closedFormLHS3` in `Family3Ladder1`. -/
def closedFormLHS3 {W : Type u} [Zero W] [Add W] (k : Nat) (S : (Fin (6 + k + 1) → Bool) → W) : W :=
  evalWeightedTerms S (termsL3 k)

/-- Auxiliary definition `closedFormRHS3` in `Family3Ladder1`. -/
def closedFormRHS3 {W : Type u} [Zero W] [Add W] (k : Nat) (S : (Fin (6 + k + 1) → Bool) → W) : W :=
  evalWeightedTerms S (termsR3 k)

/-- Net physical-subsystem coefficient vector `Q^{(3)}_{6+k}` on `Fin (6 + k) → Bool`. -/
def physNetCoeff3 (k : Nat) (A : Fin (6 + k) → Bool) : Int :=
  Int.ofNat (coeffOf subsetEqBool (termsL3 k) (extendPhys A)) -
  Int.ofNat (coeffOf subsetEqBool (termsR3 k) (extendPhys A))

theorem listOfFin_length3 {α : Type} (n : Nat) (f : Fin n → α) : (listOfFin n f).length = n := by
  induction n with | zero => rfl | succ m ih => simp [listOfFin, ih]

theorem getElem_listOfFin3 {α : Type} (n : Nat) (f : Fin n → α) (idx : Nat)
    (hidx : idx < (listOfFin n f).length) :
    (listOfFin n f)[idx]'hidx = f ⟨idx, by rw [listOfFin_length3] at hidx; exact hidx⟩ := by
  induction n with
  | zero => simp [listOfFin] at hidx
  | succ n' ihn =>
    have hidx' : idx < n' + 1 := by rw [listOfFin_length3] at hidx; exact hidx
    simp only [listOfFin]
    by_cases h : idx < n'
    · rw [List.getElem_append_left (by rw [listOfFin_length3]; exact h)]
      exact ihn (fun j => f j.castSucc) (by rw [listOfFin_length3]; exact h)
    · rw [List.getElem_append_right (by rw [listOfFin_length3]; omega)]
      have heq : idx - (listOfFin n' (fun j => f j.castSucc)).length = 0 := by
        rw [listOfFin_length3]; omega
      simp only [heq, List.getElem_singleton]
      congr 1; apply Fin.ext; dsimp; omega

theorem fin10_digit_match (r rTarget : Fin 10) (d : Nat)
    (h678 : (r == ⟨6, by decide⟩ || r == ⟨7, by decide⟩ || r == ⟨8, by decide⟩) = true)
    (hd : (d = 0 ∧ rTarget = ⟨6, by decide⟩) ∨ (d = 1 ∧ rTarget = ⟨7, by decide⟩) ∨ (d = 2 ∧ rTarget = ⟨8, by decide⟩)) :
    (if ((if r.val == 6 then 0 else if r.val == 7 then 1 else 2) == d) then 1 else 0) =
    (if (r == rTarget) then 1 else 0) := by
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (rcases r with ⟨rv, hrv⟩; match rv with
     | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => first | rfl | (simp at h678)
     | _ + 10 => omega)

theorem mem_listOfFin_iff3 {α : Type} (n : Nat) (f : Fin n → α) (x : α) :
    x ∈ listOfFin n f ↔ ∃ i : Fin n, f i = x := by
  induction n with
  | zero => simp only [listOfFin, List.not_mem_nil, false_iff]; rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    simp only [listOfFin, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi⟩ | rfl); exact ⟨i.castSucc, hi⟩; exact ⟨Fin.last m, rfl⟩
    · rintro ⟨i, rfl⟩; refine Fin.lastCases (Or.inr rfl) (fun j => Or.inl ⟨j, rfl⟩) i

theorem family3_termsL_length (k : Nat) : (termsL3 k).length = 10 + k := by
  unfold termsL3; simp only [List.length_append, listOfFin_length3]
  have := nA3_add_nB3_add_nC3 k; omega

theorem family3_termsR_length (k : Nat) : (termsR3 k).length = 12 + k := by
  unfold termsR3; simp only [List.length_append, listOfFin_length3]
  have := nA3_add_nB3_add_nC3 k; omega

theorem family3_purifier_false (k : Nat) :
    (∀ e ∈ termsL3 k, e.2 (Fin.last (6 + k)) = false) ∧
    (∀ e ∈ termsR3 k, e.2 (Fin.last (6 + k)) = false) := by
  have hne0 : (6 + k == 0) = false := beq_false_of_ne (by omega)
  have hne1 : (6 + k == 1) = false := beq_false_of_ne (by omega)
  have hne2 : (6 + k == 2) = false := beq_false_of_ne (by omega)
  have hne3 : (6 + k == 3) = false := beq_false_of_ne (by omega)
  have hne4 : (6 + k == 4) = false := beq_false_of_ne (by omega)
  have hne5 : (6 + k == 5) = false := beq_false_of_ne (by omega)
  have hAL : ∀ t, isALadGe3 k t (Fin.last (6 + k)) = false := fun t => by unfold isALadGe3; simp
  have hBL : ∀ t, isBLadLt3 k t (Fin.last (6 + k)) = false := fun t => by unfold isBLadLt3; simp
  have hCL : ∀ t, isCLadGe3 k t (Fin.last (6 + k)) = false := fun t => by unfold isCLadGe3; simp
  have hZ : ∀ t, isZRem3 k t (Fin.last (6 + k)) = false := fun t => by unfold isZRem3; simp [hAL, hCL, hne4, hne5]
  have hBp : ∀ t, isBPre3 k t (Fin.last (6 + k)) = false := fun t => by unfold isBPre3; simp [hBL, hne1]
  have hA : isA3 k (Fin.last (6 + k)) = false := by unfold isA3; simp [hAL, hne0]
  have hB : isB3 k (Fin.last (6 + k)) = false := by unfold isB3; simp [hBL, hne1]
  have hC : isC3 k (Fin.last (6 + k)) = false := by unfold isC3; simp [hCL, hne2]
  constructor
  · intro e he; unfold termsL3 at he; simp only [List.mem_append, mem_listOfFin_iff3] at he
    rcases he with ((⟨⟨iv, hiv⟩, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩
    · match iv with
      | 0 => simp [sub3BaseL, hZ, hne0]
      | 1 => simp [sub3BaseL, hZ, hne1]
      | 2 => simp [sub3BaseL, hZ, hne2]
      | 3 => simp [sub3BaseL, hZ, hne3]
      | 4 => simp [sub3BaseL, hC, hne3]
      | 5 => simp [sub3BaseL, hA, hB, hne4]
      | 6 => simp [sub3BaseL, hA, hB, hC, hne5]
      | 7 => simp [sub3BaseL, hA, hB, hne3, hne5]
      | 8 => simp [sub3BaseL, hA, hC, hne3, hne5]
      | 9 => simp [sub3BaseL, hB, hC, hne3, hne5]
      | m + 10 => omega
    · simp [sub3StepAL, hAL, hBp, hC, hne3, hne4, hne5]
    · simp [sub3StepBL, hZ, hBp]
    · simp [sub3StepCL, hA, hBp, hCL, hne3, hne4, hne5]
  · intro e he; unfold termsR3 at he; simp only [List.mem_append, mem_listOfFin_iff3] at he
    rcases he with ((⟨⟨jv, hjv⟩, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩
    · match jv with
      | 0 => simp [sub3BaseR, hZ]
      | 1 => simp [sub3BaseR, hA]
      | 2 => simp [sub3BaseR, hB]
      | 3 => simp [sub3BaseR, hC]
      | 4 => simp [sub3BaseR, hne3]
      | 5 => simp [sub3BaseR, hA, hne4]
      | 6 => simp [sub3BaseR, hB, hne4]
      | 7 => simp [sub3BaseR, hA, hB, hne5]
      | 8 => simp [sub3BaseR, hC, hne3, hne5]
      | 9 => simp [sub3BaseR, hA, hB, hC, hne3, hne5]
      | 10 => simp [sub3BaseR, hA, hB, hC, hne4, hne5]
      | 11 => simp [sub3BaseR, hA, hB, hne3, hne4, hne5]
      | m + 12 => omega
    · simp [sub3StepAR, hAL, hBp, hC, hne3, hne4, hne5]
    · simp [sub3StepBR, hZ, hBp]
    · simp [sub3StepCR, hA, hBp, hCL, hne3, hne4, hne5]

theorem isALadGe3_base (k t : Nat) (p : Fin (6 + k + 1)) (h6 : p.val < 6) :
    isALadGe3 k t p = false := by unfold isALadGe3; simp; omega
theorem isBLadLt3_base (k t : Nat) (p : Fin (6 + k + 1)) (h6 : p.val < 6) :
    isBLadLt3 k t p = false := by unfold isBLadLt3; simp; omega
theorem isCLadGe3_base (k t : Nat) (p : Fin (6 + k + 1)) (h6 : p.val < 6) :
    isCLadGe3 k t p = false := by unfold isCLadGe3; simp; omega

theorem isALadGe3_atA (k t s : Nat) (p : Fin (6 + k + 1)) (hp : p.val = 6 + 3 * s) (hs : 6 + 3 * s < 6 + k) :
    isALadGe3 k t p = decide (t ≤ s) := by
  unfold isALadGe3; apply decide_eq_decide.mpr; constructor <;> (intro h; omega)
theorem isALadGe3_atB (k t s : Nat) (p : Fin (6 + k + 1)) (hp : p.val = 6 + 3 * s + 1) :
    isALadGe3 k t p = false := by
  unfold isALadGe3; apply decide_eq_false; intro h; omega
theorem isALadGe3_atC (k t s : Nat) (p : Fin (6 + k + 1)) (hp : p.val = 6 + 3 * s + 2) :
    isALadGe3 k t p = false := by
  unfold isALadGe3; apply decide_eq_false; intro h; omega

theorem isBLadLt3_atA (k t s : Nat) (p : Fin (6 + k + 1)) (hp : p.val = 6 + 3 * s) :
    isBLadLt3 k t p = false := by
  unfold isBLadLt3; apply decide_eq_false; intro h; omega
theorem isBLadLt3_atB (k t s : Nat) (p : Fin (6 + k + 1)) (hp : p.val = 6 + 3 * s + 1) (hs : 6 + 3 * s + 1 < 6 + k) :
    isBLadLt3 k t p = decide (s < t) := by
  unfold isBLadLt3; apply decide_eq_decide.mpr; constructor <;> (intro h; omega)
theorem isBLadLt3_atC (k t s : Nat) (p : Fin (6 + k + 1)) (hp : p.val = 6 + 3 * s + 2) :
    isBLadLt3 k t p = false := by
  unfold isBLadLt3; apply decide_eq_false; intro h; omega

theorem isCLadGe3_atA (k t s : Nat) (p : Fin (6 + k + 1)) (hp : p.val = 6 + 3 * s) :
    isCLadGe3 k t p = false := by
  unfold isCLadGe3; apply decide_eq_false; intro h; omega
theorem isCLadGe3_atB (k t s : Nat) (p : Fin (6 + k + 1)) (hp : p.val = 6 + 3 * s + 1) :
    isCLadGe3 k t p = false := by
  unfold isCLadGe3; apply decide_eq_false; intro h; omega
theorem isCLadGe3_atC (k t s : Nat) (p : Fin (6 + k + 1)) (hp : p.val = 6 + 3 * s + 2) (hs : 6 + 3 * s + 2 < 6 + k) :
    isCLadGe3 k t p = decide (t ≤ s) := by
  unfold isCLadGe3; apply decide_eq_decide.mpr; constructor <;> (intro h; omega)

theorem evalPhys_physNetCoeff3 (k : Nat) (S : (Fin (6 + k + 1) → Bool) → Int) :
    evalPhys (physNetCoeff3 k) S = closedFormLHS3 k S - closedFormRHS3 k S := by
  unfold physNetCoeff3 closedFormLHS3 closedFormRHS3
  rw [evalPhys_sub_left_fn,
      evalPhys_coeffOf_eq (termsL3 k) (family3_purifier_false k).1 S,
      evalPhys_coeffOf_eq (termsR3 k) (family3_purifier_false k).2 S]

theorem physNetCoeff3_empty (k : Nat) : physNetCoeff3 k (fun _ => false) = 0 := by
  have hzero : ∀ (L : List (Nat × (Fin (6 + k + 1) → Bool))),
      (∀ e ∈ L, ∃ p, e.2 p = true) →
      coeffOf subsetEqBool L (extendPhys (fun _ : Fin (6 + k) => false)) = 0 := by
    intro L hne; induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, X⟩
      rcases hne (c, X) (.head tl) with ⟨p, hp⟩
      dsimp only at hp
      have hdiff : X ≠ extendPhys (fun _ : Fin (6 + k) => false) := by
        intro heq; have hpx := congrFun heq p
        have hfalse : extendPhys (fun _ : Fin (6 + k) => false) p = false := by
          unfold extendPhys consBoolVec; refine Fin.lastCases ?_ ?_ p <;> simp
        rw [hp, hfalse] at hpx; contradiction
      have hbf : subsetEqBool X (extendPhys (fun _ : Fin (6 + k) => false)) = false := by
        cases h : subsetEqBool X (extendPhys (fun _ : Fin (6 + k) => false)) with
        | false => rfl | true => exact False.elim (hdiff ((subsetEqBool_eq_true_iff _ _).mp h))
      simp [coeffOf, hbf, ih (fun e he => hne e (.tail _ he))]
  have hneL : ∀ e ∈ termsL3 k, ∃ p, e.2 p = true := by
    intro e he; unfold termsL3 at he; simp only [List.mem_append, mem_listOfFin_iff3] at he
    rcases he with ((⟨⟨iv, hiv⟩, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩
    · match iv with
      | 0 => exact ⟨⟨0, by omega⟩, by simp [sub3BaseL]⟩
      | 1 => exact ⟨⟨1, by omega⟩, by simp [sub3BaseL]⟩
      | 2 => exact ⟨⟨2, by omega⟩, by simp [sub3BaseL]⟩
      | 3 => exact ⟨⟨3, by omega⟩, by simp [sub3BaseL]⟩
      | 4 => exact ⟨⟨3, by omega⟩, by simp [sub3BaseL]⟩
      | 5 => exact ⟨⟨4, by omega⟩, by simp [sub3BaseL]⟩
      | 6 => exact ⟨⟨5, by omega⟩, by simp [sub3BaseL]⟩
      | 7 | 8 | 9 => exact ⟨⟨3, by omega⟩, by simp [sub3BaseL]⟩
      | m + 10 => omega
    · exact ⟨⟨3, by omega⟩, by simp [sub3StepAL]⟩
    · exact ⟨⟨4, by omega⟩, by simp [sub3StepBL, isZRem3]⟩
    · exact ⟨⟨3, by omega⟩, by simp [sub3StepCL]⟩
  have hneR : ∀ e ∈ termsR3 k, ∃ p, e.2 p = true := by
    intro e he; unfold termsR3 at he; simp only [List.mem_append, mem_listOfFin_iff3] at he
    rcases he with ((⟨⟨jv, hjv⟩, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩
    · match jv with
      | 0 => exact ⟨⟨4, by omega⟩, by simp [sub3BaseR, isZRem3]⟩
      | 1 => exact ⟨⟨0, by omega⟩, by simp [sub3BaseR, isA3]⟩
      | 2 => exact ⟨⟨1, by omega⟩, by simp [sub3BaseR, isB3]⟩
      | 3 => exact ⟨⟨2, by omega⟩, by simp [sub3BaseR, isC3]⟩
      | 4 => exact ⟨⟨3, by omega⟩, by simp [sub3BaseR]⟩
      | 5 | 6 => exact ⟨⟨4, by omega⟩, by simp [sub3BaseR]⟩
      | 7 | 8 | 9 | 10 | 11 => exact ⟨⟨5, by omega⟩, by simp [sub3BaseR]⟩
      | m + 12 => omega
    · exact ⟨⟨3, by omega⟩, by simp [sub3StepAR]⟩
    · exact ⟨⟨4, by omega⟩, by simp [sub3StepBR, isZRem3]⟩
    · exact ⟨⟨3, by omega⟩, by simp [sub3StepCR]⟩
  unfold physNetCoeff3; rw [hzero (termsL3 k) hneL, hzero (termsR3 k) hneR]; rfl

/-- Auxiliary definition `baseTrace6Of3` in `Family3Ladder1`. -/
def baseTrace6Of3 (k : Nat) (X : Fin (6 + k + 1) → Bool) : Nat :=
  (if X ⟨0, by omega⟩ then 1 else 0) + (if X ⟨1, by omega⟩ then 2 else 0) +
  (if X ⟨2, by omega⟩ then 4 else 0) + (if X ⟨3, by omega⟩ then 8 else 0) +
  (if X ⟨4, by omega⟩ then 16 else 0) + (if X ⟨5, by omega⟩ then 32 else 0)

theorem sub3BaseL_trace (k : Nat) (i : Fin 10) :
    baseTrace6Of3 k (sub3BaseL k i) =
      match i.val with
      | 0 => 49 | 1 => 50 | 2 => 52 | 3 => 56 | 4 => 12
      | 5 => 19 | 6 => 39 | 7 => 43 | 8 => 45 | _ => 46 := by
  unfold baseTrace6Of3 sub3BaseL isZRem3 isA3 isB3 isC3 isALadGe3 isBLadLt3 isCLadGe3
  rcases i with ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl | m + 10 => omega

theorem sub3BaseR_trace (k : Nat) (j : Fin 12) :
    baseTrace6Of3 k (sub3BaseR k j) =
      match j.val with
      | 0 => 48 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 8 | 5 => 17
      | 6 => 18 | 7 => 35 | 8 => 44 | 9 => 47 | 10 => 55 | _ => 59 := by
  unfold baseTrace6Of3 sub3BaseR isZRem3 isA3 isB3 isC3 isALadGe3 isBLadLt3 isCLadGe3
  rcases j with ⟨jv, hjv⟩; match jv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl | m + 12 => omega

theorem sub3StepAL_trace (k : Nat) (t : Fin (nA3 k)) : baseTrace6Of3 k (sub3StepAL k t) = 62 := by
  unfold baseTrace6Of3 sub3StepAL isALadGe3 isBPre3 isBLadLt3 isC3 isCLadGe3; rfl
theorem sub3StepAR_trace (k : Nat) (t : Fin (nA3 k)) : baseTrace6Of3 k (sub3StepAR k t) = 62 := by
  unfold baseTrace6Of3 sub3StepAR isALadGe3 isBPre3 isBLadLt3 isC3 isCLadGe3; rfl
theorem sub3StepBL_trace (k : Nat) (t : Fin (nB3 k)) : baseTrace6Of3 k (sub3StepBL k t) = 50 := by
  unfold baseTrace6Of3 sub3StepBL isZRem3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3; rfl
theorem sub3StepBR_trace (k : Nat) (t : Fin (nB3 k)) : baseTrace6Of3 k (sub3StepBR k t) = 50 := by
  unfold baseTrace6Of3 sub3StepBR isZRem3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3; rfl
theorem sub3StepCL_trace (k : Nat) (t : Fin (nC3 k)) : baseTrace6Of3 k (sub3StepCL k t) = 59 := by
  unfold baseTrace6Of3 sub3StepCL isA3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3; rfl
theorem sub3StepCR_trace (k : Nat) (t : Fin (nC3 k)) : baseTrace6Of3 k (sub3StepCR k t) = 59 := by
  unfold baseTrace6Of3 sub3StepCR isA3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3; rfl

theorem coeffOf_eq_zero_of_ne3 {P : Nat}
    (L : List (Nat × (Fin P → Bool))) (X : Fin P → Bool)
    (hne : ∀ e ∈ L, e.2 ≠ X) : coeffOf subsetEqBool L X = 0 := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, Y⟩
    have hbf : subsetEqBool Y X = false := by
      cases h : subsetEqBool Y X with
      | false => rfl | true => exact False.elim (hne (c, Y) (.head tl) ((subsetEqBool_eq_true_iff _ _).mp h))
    simp [coeffOf, hbf, ih (fun e he => hne e (.tail _ he))]

/-- Canonical primitive subsystem `S(C4)` (`sub3BaseL k 4`, trace `12`) has net coefficient `+1`. -/
def primSub3 (k : Nat) : Fin (6 + k) → Bool :=
  initBoolVec (sub3BaseL k ⟨4, by decide⟩)

theorem physNetCoeff3_primSub3 (k : Nat) : physNetCoeff3 k (primSub3 k) = 1 := by
  have hExt : extendPhys (primSub3 k) = sub3BaseL k ⟨4, by decide⟩ := by
    funext p; unfold primSub3 extendPhys consBoolVec initBoolVec
    refine Fin.lastCases ?_ (fun _ => by simp) p
    have hpur := (family3_purifier_false k).1 (1, sub3BaseL k ⟨4, by decide⟩)
      (by unfold termsL3; simp only [List.mem_append, mem_listOfFin_iff3]; exact Or.inl (Or.inl (Or.inl ⟨⟨4, by decide⟩, rfl⟩)))
    simpa using hpur.symm
  unfold physNetCoeff3; rw [hExt]
  have hR0 : coeffOf subsetEqBool (termsR3 k) (sub3BaseL k ⟨4, by decide⟩) = 0 := by
    apply coeffOf_eq_zero_of_ne3; intro e he heq
    have htr := congrArg (baseTrace6Of3 k) heq; rw [sub3BaseL_trace] at htr
    unfold termsR3 at he; simp only [List.mem_append, mem_listOfFin_iff3] at he
    rcases he with ((⟨⟨jv, hjv⟩, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩
    · rw [sub3BaseR_trace] at htr; match jv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => simp at htr | m + 12 => omega
    · rw [sub3StepAR_trace] at htr; simp at htr
    · rw [sub3StepBR_trace] at htr; simp at htr
    · rw [sub3StepCR_trace] at htr; simp at htr
  have hLA : coeffOf subsetEqBool (listOfFin (nA3 k) (fun t => (1, sub3StepAL k t))) (sub3BaseL k ⟨4, by decide⟩) = 0 := by
    apply coeffOf_eq_zero_of_ne3; intro e he heq; rcases (mem_listOfFin_iff3 _ _ _).mp he with ⟨t, rfl⟩
    have htr := congrArg (baseTrace6Of3 k) heq; rw [sub3StepAL_trace, sub3BaseL_trace] at htr; simp at htr
  have hLB : coeffOf subsetEqBool (listOfFin (nB3 k) (fun t => (1, sub3StepBL k t))) (sub3BaseL k ⟨4, by decide⟩) = 0 := by
    apply coeffOf_eq_zero_of_ne3; intro e he heq; rcases (mem_listOfFin_iff3 _ _ _).mp he with ⟨t, rfl⟩
    have htr := congrArg (baseTrace6Of3 k) heq; rw [sub3StepBL_trace, sub3BaseL_trace] at htr; simp at htr
  have hLC : coeffOf subsetEqBool (listOfFin (nC3 k) (fun t => (1, sub3StepCL k t))) (sub3BaseL k ⟨4, by decide⟩) = 0 := by
    apply coeffOf_eq_zero_of_ne3; intro e he heq; rcases (mem_listOfFin_iff3 _ _ _).mp he with ⟨t, rfl⟩
    have htr := congrArg (baseTrace6Of3 k) heq; rw [sub3StepCL_trace, sub3BaseL_trace] at htr; simp at htr
  have hL_base : coeffOf subsetEqBool (listOfFin 10 (fun i => (w3BaseL i, sub3BaseL k i))) (sub3BaseL k ⟨4, by decide⟩) = 1 := by
    have hcoeff_lof : ∀ (n : Nat) (f : Fin n → Nat × (Fin (6 + k + 1) → Bool)) (X : Fin (6 + k + 1) → Bool),
        coeffOf subsetEqBool (listOfFin n f) X =
          sumFin n (fun i => if subsetEqBool (f i).2 X then (f i).1 else 0) := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro f X; simp only [listOfFin, coeffOf_append, sumFin, ih (fun i => f i.castSucc)]
        simp [coeffOf]
    rw [hcoeff_lof]
    have hpt : ∀ i : Fin 10,
        (if subsetEqBool (sub3BaseL k i) (sub3BaseL k ⟨4, by decide⟩) then w3BaseL i else 0) =
          (if i == ⟨4, by decide⟩ then 1 else 0) := by
      intro i
      by_cases hi : i = ⟨4, by decide⟩
      · subst hi; rw [(subsetEqBool_eq_true_iff _ _).mpr rfl]; rfl
      · have hbf : subsetEqBool (sub3BaseL k i) (sub3BaseL k ⟨4, by decide⟩) = false := by
          cases h : subsetEqBool (sub3BaseL k i) (sub3BaseL k ⟨4, by decide⟩) with
          | false => rfl
          | true =>
            have htr := congrArg (baseTrace6Of3 k) ((subsetEqBool_eq_true_iff _ _).mp h)
            rw [sub3BaseL_trace, sub3BaseL_trace] at htr
            rcases i with ⟨iv, hiv⟩; match iv with
            | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 => simp at htr
            | 4 => exact False.elim (hi rfl)
            | m + 10 => omega
        rw [hbf, beq_false_of_ne hi]; rfl
    rw [sumFin_congr 10 _ _ hpt, sumFin_ite_eq ⟨4, by decide⟩ (fun _ => 1)]
  unfold termsL3; rw [coeffOf_append, coeffOf_append, coeffOf_append, hL_base, hLA, hLB, hLC, hR0]; rfl

theorem family3_primitive (k : Nat) (d : Int) (hd : ∀ A, d ∣ physNetCoeff3 k A) :
    d = 1 ∨ d = -1 := by
  have h1 : d ∣ (1 : Int) := by rw [← physNetCoeff3_primSub3 k]; exact hd (primSub3 k)
  rcases h1 with ⟨m, hm⟩
  by_cases hd0 : d = 0
  · subst hd0; simp at hm
  · by_cases hdp : 0 < d
    · have hm1 : 1 ≤ m := by
        apply Decidable.byContradiction; intro h; have : m ≤ 0 := by omega
        have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hdp) this; omega
      have hd1 : d ≤ 1 := by
        apply Decidable.byContradiction; intro h; have : 2 ≤ d := by omega
        have := Int.mul_le_mul this hm1 (by omega) (by omega); omega
      left; omega
    · have hm1 : m ≤ -1 := by
        apply Decidable.byContradiction; intro h; have : 0 ≤ m := by omega
        have := Int.mul_nonpos_of_nonpos_of_nonneg (show d ≤ 0 by omega) this; omega
      have hdm : -d ≤ 1 := by
        apply Decidable.byContradiction; intro h; have : 2 ≤ -d := by omega
        have hmul := Int.mul_le_mul ‹2 ≤ -d› (show 1 ≤ -m by omega) (by omega) (by omega)
        have heq : (-d) * (-m) = d * m := by rw [Int.neg_mul_neg]
        omega
      right; omega

/-- All `22 + 2k` terms of `termsL3 k ++ termsR3 k` are pairwise distinct (`nnz = 22 + 2k`, zero cancellation). -/
theorem family3_terms_pairwise_distinct (k : Nat) :
    ((termsL3 k ++ termsR3 k).map Prod.snd).Nodup ∧
    ((termsL3 k ++ termsR3 k).map Prod.snd).length = 22 + 2 * k := by
  have hlen : ((termsL3 k ++ termsR3 k).map Prod.snd).length = 22 + 2 * k := by
    simp only [List.length_map, List.length_append, family3_termsL_length, family3_termsR_length]; omega
  have hStepAL_inj : ∀ t1 t2 : Fin (nA3 k), sub3StepAL k t1 = sub3StepAL k t2 → t1 = t2 := by
    intro t1 t2 heq; apply Decidable.byContradiction; intro hne
    have hlt_or : t1.val < t2.val ∨ t2.val < t1.val := by have : t1.val ≠ t2.val := fun h => hne (Fin.ext h); omega
    rcases hlt_or with hlt | hlt
    · have hlt_k : 6 + 3 * t1.val + 1 < 6 + k := by unfold nA3 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 3 * t1.val + 1, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t1.val + 1 := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
      have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub3StepAL isBPre3 isC3 at h1
      rw [isALadGe3_atB k _ t1.val p hp, isALadGe3_atB k _ t1.val p hp,
          isBLadLt3_atB k _ t1.val p hp hlt_k, isBLadLt3_atB k _ t1.val p hp hlt_k,
          isCLadGe3_atB k _ t1.val p hp, hne1, hne2, hne3, hne4, hne5] at h1
      have hF : decide (t1.val < t1.val) = false := decide_eq_false (Nat.lt_irrefl _)
      have hT : decide (t1.val < t2.val) = true := decide_eq_true hlt
      rw [hF, hT] at h1; simp at h1
    · have hlt_k : 6 + 3 * t2.val + 1 < 6 + k := by unfold nA3 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 3 * t2.val + 1, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t2.val + 1 := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
      have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub3StepAL isBPre3 isC3 at h1
      rw [isALadGe3_atB k _ t2.val p hp, isALadGe3_atB k _ t2.val p hp,
          isBLadLt3_atB k _ t2.val p hp hlt_k, isBLadLt3_atB k _ t2.val p hp hlt_k,
          isCLadGe3_atB k _ t2.val p hp, hne1, hne2, hne3, hne4, hne5] at h1
      have hT : decide (t2.val < t1.val) = true := decide_eq_true hlt
      have hF : decide (t2.val < t2.val) = false := decide_eq_false (Nat.lt_irrefl _)
      rw [hT, hF] at h1; simp at h1
  have hStepAR_inj : ∀ t1 t2 : Fin (nA3 k), sub3StepAR k t1 = sub3StepAR k t2 → t1 = t2 := by
    intro t1 t2 heq; apply Decidable.byContradiction; intro hne
    have hlt_or : t1.val < t2.val ∨ t2.val < t1.val := by have : t1.val ≠ t2.val := fun h => hne (Fin.ext h); omega
    rcases hlt_or with hlt | hlt
    · have hlt_k : 6 + 3 * t1.val < 6 + k := by unfold nA3 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 3 * t1.val, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t1.val := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
      have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub3StepAR isBPre3 isC3 at h1
      rw [isALadGe3_atA k _ t1.val p hp hlt_k, isALadGe3_atA k _ t1.val p hp hlt_k,
          isBLadLt3_atA k _ t1.val p hp, isBLadLt3_atA k _ t1.val p hp,
          isCLadGe3_atA k _ t1.val p hp, hne1, hne2, hne3, hne4, hne5] at h1
      have hT : decide (t1.val ≤ t1.val) = true := decide_eq_true (Nat.le_refl _)
      have hF : decide (t2.val ≤ t1.val) = false := decide_eq_false (by omega)
      rw [hT, hF] at h1; simp at h1
    · have hlt_k : 6 + 3 * t2.val < 6 + k := by unfold nA3 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 3 * t2.val, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t2.val := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
      have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub3StepAR isBPre3 isC3 at h1
      rw [isALadGe3_atA k _ t2.val p hp hlt_k, isALadGe3_atA k _ t2.val p hp hlt_k,
          isBLadLt3_atA k _ t2.val p hp, isBLadLt3_atA k _ t2.val p hp,
          isCLadGe3_atA k _ t2.val p hp, hne1, hne2, hne3, hne4, hne5] at h1
      have hF : decide (t1.val ≤ t2.val) = false := decide_eq_false (by omega)
      have hT : decide (t2.val ≤ t2.val) = true := decide_eq_true (Nat.le_refl _)
      rw [hF, hT] at h1; simp at h1
  have hStepAL_ne_AR : ∀ t1 t2 : Fin (nA3 k), sub3StepAL k t1 ≠ sub3StepAR k t2 := by
    intro t1 t2 heq
    by_cases hteq : t1.val = t2.val
    · have hlt_k : 6 + 3 * t1.val < 6 + k := by unfold nA3 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 3 * t1.val, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t1.val := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
      have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub3StepAL sub3StepAR isBPre3 isC3 at h1
      rw [isALadGe3_atA k _ t1.val p hp hlt_k, isALadGe3_atA k _ t1.val p hp hlt_k,
          isBLadLt3_atA k _ t1.val p hp, isBLadLt3_atA k _ t1.val p hp,
          isCLadGe3_atA k _ t1.val p hp, hne1, hne2, hne3, hne4, hne5] at h1
      have hF : decide (t1.val + 1 ≤ t1.val) = false := decide_eq_false (by omega)
      have hT : decide (t2.val ≤ t1.val) = true := decide_eq_true (by omega)
      rw [hF, hT] at h1; simp at h1
    · by_cases hlt : t1.val < t2.val
      · have hlt_k : 6 + 3 * t1.val + 1 < 6 + k := by unfold nA3 at *; omega
        let p : Fin (6 + k + 1) := ⟨6 + 3 * t1.val + 1, by omega⟩
        have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t1.val + 1 := rfl
        have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
        have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
        have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
        have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
        have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
        unfold sub3StepAL sub3StepAR isBPre3 isC3 at h1
        rw [isALadGe3_atB k _ t1.val p hp, isALadGe3_atB k _ t1.val p hp,
            isBLadLt3_atB k _ t1.val p hp hlt_k, isBLadLt3_atB k _ t1.val p hp hlt_k,
            isCLadGe3_atB k _ t1.val p hp, hne1, hne2, hne3, hne4, hne5] at h1
        have hF : decide (t1.val < t1.val) = false := decide_eq_false (Nat.lt_irrefl _)
        have hT : decide (t1.val < t2.val) = true := decide_eq_true hlt
        rw [hF, hT] at h1; simp at h1
      · have hlt_k : 6 + 3 * t2.val + 1 < 6 + k := by unfold nA3 at *; omega
        let p : Fin (6 + k + 1) := ⟨6 + 3 * t2.val + 1, by omega⟩
        have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t2.val + 1 := rfl
        have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
        have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
        have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
        have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
        have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
        unfold sub3StepAL sub3StepAR isBPre3 isC3 at h1
        rw [isALadGe3_atB k _ t2.val p hp, isALadGe3_atB k _ t2.val p hp,
            isBLadLt3_atB k _ t2.val p hp hlt_k, isBLadLt3_atB k _ t2.val p hp hlt_k,
            isCLadGe3_atB k _ t2.val p hp, hne1, hne2, hne3, hne4, hne5] at h1
        have hT : decide (t2.val < t1.val) = true := decide_eq_true (by omega)
        have hF : decide (t2.val < t2.val) = false := decide_eq_false (Nat.lt_irrefl _)
        rw [hT, hF] at h1; simp at h1
  have hStepBL_inj : ∀ t1 t2 : Fin (nB3 k), sub3StepBL k t1 = sub3StepBL k t2 → t1 = t2 := by
    intro t1 t2 heq; apply Decidable.byContradiction; intro hne
    have hlt_or : t1.val < t2.val ∨ t2.val < t1.val := by have : t1.val ≠ t2.val := fun h => hne (Fin.ext h); omega
    rcases hlt_or with hlt | hlt
    · have hlt_k : 6 + 3 * t2.val + 1 < 6 + k := by unfold nB3 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 3 * t2.val + 1, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t2.val + 1 := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub3StepBL isZRem3 isBPre3 at h1
      rw [isALadGe3_atB k _ t2.val p hp, isALadGe3_atB k _ t2.val p hp,
          isBLadLt3_atB k _ t2.val p hp hlt_k, isBLadLt3_atB k _ t2.val p hp hlt_k,
          isCLadGe3_atB k _ t2.val p hp, isCLadGe3_atB k _ t2.val p hp, hne1, hne4, hne5] at h1
      have hF : decide (t2.val < t1.val + 1) = false := decide_eq_false (by omega)
      have hT : decide (t2.val < t2.val + 1) = true := decide_eq_true (by omega)
      rw [hF, hT] at h1; simp at h1
    · have hlt_k : 6 + 3 * t1.val + 1 < 6 + k := by unfold nB3 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 3 * t1.val + 1, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t1.val + 1 := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub3StepBL isZRem3 isBPre3 at h1
      rw [isALadGe3_atB k _ t1.val p hp, isALadGe3_atB k _ t1.val p hp,
          isBLadLt3_atB k _ t1.val p hp hlt_k, isBLadLt3_atB k _ t1.val p hp hlt_k,
          isCLadGe3_atB k _ t1.val p hp, isCLadGe3_atB k _ t1.val p hp, hne1, hne4, hne5] at h1
      have hT : decide (t1.val < t1.val + 1) = true := decide_eq_true (by omega)
      have hF : decide (t1.val < t2.val + 1) = false := decide_eq_false (by omega)
      rw [hT, hF] at h1; simp at h1
  have hStepBR_inj : ∀ t1 t2 : Fin (nB3 k), sub3StepBR k t1 = sub3StepBR k t2 → t1 = t2 := by
    intro t1 t2 heq; apply Decidable.byContradiction; intro hne
    have hlt_or : t1.val < t2.val ∨ t2.val < t1.val := by have : t1.val ≠ t2.val := fun h => hne (Fin.ext h); omega
    rcases hlt_or with hlt | hlt
    · have hlt_k : 6 + 3 * t1.val + 1 < 6 + k := by unfold nB3 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 3 * t1.val + 1, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t1.val + 1 := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub3StepBR isZRem3 isBPre3 at h1
      rw [isALadGe3_atB k _ t1.val p hp, isALadGe3_atB k _ t1.val p hp,
          isBLadLt3_atB k _ t1.val p hp hlt_k, isBLadLt3_atB k _ t1.val p hp hlt_k,
          isCLadGe3_atB k _ t1.val p hp, isCLadGe3_atB k _ t1.val p hp, hne1, hne4, hne5] at h1
      have hF : decide (t1.val < t1.val) = false := decide_eq_false (Nat.lt_irrefl _)
      have hT : decide (t1.val < t2.val) = true := decide_eq_true hlt
      rw [hF, hT] at h1; simp at h1
    · have hlt_k : 6 + 3 * t2.val + 1 < 6 + k := by unfold nB3 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 3 * t2.val + 1, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t2.val + 1 := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub3StepBR isZRem3 isBPre3 at h1
      rw [isALadGe3_atB k _ t2.val p hp, isALadGe3_atB k _ t2.val p hp,
          isBLadLt3_atB k _ t2.val p hp hlt_k, isBLadLt3_atB k _ t2.val p hp hlt_k,
          isCLadGe3_atB k _ t2.val p hp, isCLadGe3_atB k _ t2.val p hp, hne1, hne4, hne5] at h1
      have hT : decide (t2.val < t1.val) = true := decide_eq_true hlt
      have hF : decide (t2.val < t2.val) = false := decide_eq_false (Nat.lt_irrefl _)
      rw [hT, hF] at h1; simp at h1
  have hStepBL_ne_BR : ∀ t1 t2 : Fin (nB3 k), sub3StepBL k t1 ≠ sub3StepBR k t2 := by
    intro t1 t2 heq
    by_cases hteq : t1.val = t2.val
    · have hlt_k : 6 + 3 * t1.val + 1 < 6 + k := by unfold nB3 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 3 * t1.val + 1, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t1.val + 1 := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub3StepBL sub3StepBR isZRem3 isBPre3 at h1
      rw [isALadGe3_atB k _ t1.val p hp, isALadGe3_atB k _ t1.val p hp,
          isBLadLt3_atB k _ t1.val p hp hlt_k, isBLadLt3_atB k _ t1.val p hp hlt_k,
          isCLadGe3_atB k _ t1.val p hp, isCLadGe3_atB k _ t1.val p hp, hne1, hne4, hne5] at h1
      have hT : decide (t1.val < t1.val + 1) = true := decide_eq_true (by omega)
      have hF : decide (t1.val < t2.val) = false := decide_eq_false (by omega)
      rw [hT, hF] at h1; simp at h1
    · by_cases hlt : t1.val < t2.val
      · have hlt_k : 6 + 3 * (t1.val + 1) < 6 + k := by unfold nB3 at *; omega
        let p : Fin (6 + k + 1) := ⟨6 + 3 * (t1.val + 1), by omega⟩
        have h1 := congrFun heq p; have hp : p.val = 6 + 3 * (t1.val + 1) := rfl
        have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
        have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
        have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
        unfold sub3StepBL sub3StepBR isZRem3 isBPre3 at h1
        rw [isALadGe3_atA k _ (t1.val + 1) p hp hlt_k, isALadGe3_atA k _ (t1.val + 1) p hp hlt_k,
            isBLadLt3_atA k _ (t1.val + 1) p hp, isBLadLt3_atA k _ (t1.val + 1) p hp,
            isCLadGe3_atA k _ (t1.val + 1) p hp, isCLadGe3_atA k _ (t1.val + 1) p hp, hne1, hne4, hne5] at h1
        have hT : decide (t1.val + 1 ≤ t1.val + 1) = true := decide_eq_true (Nat.le_refl _)
        have hF : decide (t2.val + 1 ≤ t1.val + 1) = false := decide_eq_false (by omega)
        rw [hT, hF] at h1; simp at h1
      · have hlt_k : 6 + 3 * (t2.val + 1) < 6 + k := by unfold nB3 at *; omega
        let p : Fin (6 + k + 1) := ⟨6 + 3 * (t2.val + 1), by omega⟩
        have h1 := congrFun heq p; have hp : p.val = 6 + 3 * (t2.val + 1) := rfl
        have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
        have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
        have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
        unfold sub3StepBL sub3StepBR isZRem3 isBPre3 at h1
        rw [isALadGe3_atA k _ (t2.val + 1) p hp hlt_k, isALadGe3_atA k _ (t2.val + 1) p hp hlt_k,
            isBLadLt3_atA k _ (t2.val + 1) p hp, isBLadLt3_atA k _ (t2.val + 1) p hp,
            isCLadGe3_atA k _ (t2.val + 1) p hp, isCLadGe3_atA k _ (t2.val + 1) p hp, hne1, hne4, hne5] at h1
        have hF : decide (t1.val + 1 ≤ t2.val + 1) = false := decide_eq_false (by omega)
        have hT : decide (t2.val + 1 ≤ t2.val + 1) = true := decide_eq_true (Nat.le_refl _)
        rw [hF, hT] at h1; simp at h1
  have hStepCL_inj : ∀ t1 t2 : Fin (nC3 k), sub3StepCL k t1 = sub3StepCL k t2 → t1 = t2 := by
    intro t1 t2 heq; apply Decidable.byContradiction; intro hne
    have hlt_or : t1.val < t2.val ∨ t2.val < t1.val := by have : t1.val ≠ t2.val := fun h => hne (Fin.ext h); omega
    rcases hlt_or with hlt | hlt
    · have hlt_k : 6 + 3 * t1.val + 1 < 6 + k := by unfold nC3 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 3 * t1.val + 1, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t1.val + 1 := rfl
      have hne0 : (p.val == 0) = false := beq_false_of_ne (by omega)
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub3StepCL isA3 isBPre3 at h1
      rw [isALadGe3_atB k _ t1.val p hp, isBLadLt3_atB k _ t1.val p hp hlt_k, isBLadLt3_atB k _ t1.val p hp hlt_k,
          isCLadGe3_atB k _ t1.val p hp, isCLadGe3_atB k _ t1.val p hp, hne0, hne1, hne3, hne4, hne5] at h1
      have hF : decide (t1.val < t1.val) = false := decide_eq_false (Nat.lt_irrefl _)
      have hT : decide (t1.val < t2.val) = true := decide_eq_true hlt
      rw [hF, hT] at h1; simp at h1
    · have hlt_k : 6 + 3 * t2.val + 1 < 6 + k := by unfold nC3 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 3 * t2.val + 1, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t2.val + 1 := rfl
      have hne0 : (p.val == 0) = false := beq_false_of_ne (by omega)
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub3StepCL isA3 isBPre3 at h1
      rw [isALadGe3_atB k _ t2.val p hp, isBLadLt3_atB k _ t2.val p hp hlt_k, isBLadLt3_atB k _ t2.val p hp hlt_k,
          isCLadGe3_atB k _ t2.val p hp, isCLadGe3_atB k _ t2.val p hp, hne0, hne1, hne3, hne4, hne5] at h1
      have hT : decide (t2.val < t1.val) = true := decide_eq_true hlt
      have hF : decide (t2.val < t2.val) = false := decide_eq_false (Nat.lt_irrefl _)
      rw [hT, hF] at h1; simp at h1
  have hStepCR_inj : ∀ t1 t2 : Fin (nC3 k), sub3StepCR k t1 = sub3StepCR k t2 → t1 = t2 := by
    intro t1 t2 heq; apply Decidable.byContradiction; intro hne
    have hlt_or : t1.val < t2.val ∨ t2.val < t1.val := by have : t1.val ≠ t2.val := fun h => hne (Fin.ext h); omega
    rcases hlt_or with hlt | hlt
    · have hlt_k : 6 + 3 * t1.val + 2 < 6 + k := by unfold nC3 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 3 * t1.val + 2, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t1.val + 2 := rfl
      have hne0 : (p.val == 0) = false := beq_false_of_ne (by omega)
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub3StepCR isA3 isBPre3 at h1
      rw [isALadGe3_atC k _ t1.val p hp, isBLadLt3_atC k _ t1.val p hp, isBLadLt3_atC k _ t1.val p hp,
          isCLadGe3_atC k _ t1.val p hp hlt_k, isCLadGe3_atC k _ t1.val p hp hlt_k, hne0, hne1, hne3, hne4, hne5] at h1
      have hT : decide (t1.val ≤ t1.val) = true := decide_eq_true (Nat.le_refl _)
      have hF : decide (t2.val ≤ t1.val) = false := decide_eq_false (by omega)
      rw [hT, hF] at h1; simp at h1
    · have hlt_k : 6 + 3 * t2.val + 2 < 6 + k := by unfold nC3 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 3 * t2.val + 2, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t2.val + 2 := rfl
      have hne0 : (p.val == 0) = false := beq_false_of_ne (by omega)
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub3StepCR isA3 isBPre3 at h1
      rw [isALadGe3_atC k _ t2.val p hp, isBLadLt3_atC k _ t2.val p hp, isBLadLt3_atC k _ t2.val p hp,
          isCLadGe3_atC k _ t2.val p hp hlt_k, isCLadGe3_atC k _ t2.val p hp hlt_k, hne0, hne1, hne3, hne4, hne5] at h1
      have hF : decide (t1.val ≤ t2.val) = false := decide_eq_false (by omega)
      have hT : decide (t2.val ≤ t2.val) = true := decide_eq_true (Nat.le_refl _)
      rw [hF, hT] at h1; simp at h1
  have hStepCL_ne_CR : ∀ t1 t2 : Fin (nC3 k), sub3StepCL k t1 ≠ sub3StepCR k t2 := by
    intro t1 t2 heq
    by_cases hteq : t1.val = t2.val
    · have hlt_k : 6 + 3 * t1.val + 2 < 6 + k := by unfold nC3 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 3 * t1.val + 2, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t1.val + 2 := rfl
      have hne0 : (p.val == 0) = false := beq_false_of_ne (by omega)
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub3StepCL sub3StepCR isA3 isBPre3 at h1
      rw [isALadGe3_atC k _ t1.val p hp, isBLadLt3_atC k _ t1.val p hp, isBLadLt3_atC k _ t1.val p hp,
          isCLadGe3_atC k _ t1.val p hp hlt_k, isCLadGe3_atC k _ t1.val p hp hlt_k, hne0, hne1, hne3, hne4, hne5] at h1
      have hF : decide (t1.val + 1 ≤ t1.val) = false := decide_eq_false (by omega)
      have hT : decide (t2.val ≤ t1.val) = true := decide_eq_true (by omega)
      rw [hF, hT] at h1; simp at h1
    · by_cases hlt : t1.val < t2.val
      · have hlt_k : 6 + 3 * t1.val + 1 < 6 + k := by unfold nC3 at *; omega
        let p : Fin (6 + k + 1) := ⟨6 + 3 * t1.val + 1, by omega⟩
        have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t1.val + 1 := rfl
        have hne0 : (p.val == 0) = false := beq_false_of_ne (by omega)
        have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
        have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
        have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
        have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
        unfold sub3StepCL sub3StepCR isA3 isBPre3 at h1
        rw [isALadGe3_atB k _ t1.val p hp, isBLadLt3_atB k _ t1.val p hp hlt_k, isBLadLt3_atB k _ t1.val p hp hlt_k,
            isCLadGe3_atB k _ t1.val p hp, isCLadGe3_atB k _ t1.val p hp, hne0, hne1, hne3, hne4, hne5] at h1
        have hF : decide (t1.val < t1.val) = false := decide_eq_false (Nat.lt_irrefl _)
        have hT : decide (t1.val < t2.val) = true := decide_eq_true hlt
        rw [hF, hT] at h1; simp at h1
      · have hlt_k : 6 + 3 * t2.val + 1 < 6 + k := by unfold nC3 at *; omega
        let p : Fin (6 + k + 1) := ⟨6 + 3 * t2.val + 1, by omega⟩
        have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t2.val + 1 := rfl
        have hne0 : (p.val == 0) = false := beq_false_of_ne (by omega)
        have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
        have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
        have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
        have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
        unfold sub3StepCL sub3StepCR isA3 isBPre3 at h1
        rw [isALadGe3_atB k _ t2.val p hp, isBLadLt3_atB k _ t2.val p hp hlt_k, isBLadLt3_atB k _ t2.val p hp hlt_k,
            isCLadGe3_atB k _ t2.val p hp, isCLadGe3_atB k _ t2.val p hp, hne0, hne1, hne3, hne4, hne5] at h1
        have hT : decide (t2.val < t1.val) = true := decide_eq_true (by omega)
        have hF : decide (t2.val < t2.val) = false := decide_eq_false (Nat.lt_irrefl _)
        rw [hT, hF] at h1; simp at h1
  have hBaseL1_ne_BL : ∀ t : Fin (nB3 k), sub3BaseL k ⟨1, by decide⟩ ≠ sub3StepBL k t := by
    intro t heq; have hlt_k : 6 + 3 * 0 < 6 + k := by have := t.isLt; unfold nB3 at *; omega
    let p : Fin (6 + k + 1) := ⟨6 + 3 * 0, by omega⟩
    have h1 := congrFun heq p; have hp : p.val = 6 + 3 * 0 := rfl
    have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold sub3BaseL sub3StepBL isZRem3 isBPre3 at h1
    rw [isALadGe3_atA k _ 0 p hp hlt_k, isALadGe3_atA k _ 0 p hp hlt_k,
        isBLadLt3_atA k _ 0 p hp, isCLadGe3_atA k _ 0 p hp, isCLadGe3_atA k _ 0 p hp, hne1, hne4, hne5] at h1
    have hT : decide (0 ≤ 0) = true := rfl
    have hF : decide (t.val + 1 ≤ 0) = false := decide_eq_false (by omega)
    rw [hT, hF] at h1; simp at h1
  have hBaseL1_ne_BR : ∀ t : Fin (nB3 k), sub3BaseL k ⟨1, by decide⟩ ≠ sub3StepBR k t := by
    intro t heq; have hlt_k : 6 + 3 * 0 < 6 + k := by have := t.isLt; unfold nB3 at *; omega
    let p : Fin (6 + k + 1) := ⟨6 + 3 * 0, by omega⟩
    have h1 := congrFun heq p; have hp : p.val = 6 + 3 * 0 := rfl
    have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold sub3BaseL sub3StepBR isZRem3 isBPre3 at h1
    rw [isALadGe3_atA k _ 0 p hp hlt_k, isALadGe3_atA k _ 0 p hp hlt_k,
        isBLadLt3_atA k _ 0 p hp, isCLadGe3_atA k _ 0 p hp, isCLadGe3_atA k _ 0 p hp, hne1, hne4, hne5] at h1
    have hT : decide (0 ≤ 0) = true := rfl
    have hF : decide (t.val + 1 ≤ 0) = false := decide_eq_false (by omega)
    rw [hT, hF] at h1; simp at h1
  have hBaseR11_ne_CL : ∀ t : Fin (nC3 k), sub3BaseR k ⟨11, by decide⟩ ≠ sub3StepCL k t := by
    intro t heq; have hlt_k : 6 + 3 * t.val + 1 < 6 + k := by unfold nC3 at *; omega
    have hlt_b : t.val < nB3 k := by unfold nB3 nC3 at *; omega
    let p : Fin (6 + k + 1) := ⟨6 + 3 * t.val + 1, by omega⟩
    have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t.val + 1 := rfl
    have hne0 : (p.val == 0) = false := beq_false_of_ne (by omega)
    have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold sub3BaseR sub3StepCL isA3 isB3 isBPre3 at h1
    rw [isALadGe3_atB k _ t.val p hp, isBLadLt3_atB k _ t.val p hp hlt_k, isBLadLt3_atB k _ t.val p hp hlt_k,
        isCLadGe3_atB k _ t.val p hp, hne0, hne1, hne3, hne4, hne5] at h1
    have hT : decide (t.val < nB3 k) = true := decide_eq_true hlt_b
    have hF : decide (t.val < t.val) = false := decide_eq_false (Nat.lt_irrefl _)
    rw [hT, hF] at h1; simp at h1
  have hBaseR11_ne_CR : ∀ t : Fin (nC3 k), sub3BaseR k ⟨11, by decide⟩ ≠ sub3StepCR k t := by
    intro t heq; have hlt_k : 6 + 3 * t.val + 1 < 6 + k := by unfold nC3 at *; omega
    have hlt_b : t.val < nB3 k := by unfold nB3 nC3 at *; omega
    let p : Fin (6 + k + 1) := ⟨6 + 3 * t.val + 1, by omega⟩
    have h1 := congrFun heq p; have hp : p.val = 6 + 3 * t.val + 1 := rfl
    have hne0 : (p.val == 0) = false := beq_false_of_ne (by omega)
    have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold sub3BaseR sub3StepCR isA3 isB3 isBPre3 at h1
    rw [isALadGe3_atB k _ t.val p hp, isBLadLt3_atB k _ t.val p hp hlt_k, isBLadLt3_atB k _ t.val p hp hlt_k,
        isCLadGe3_atB k _ t.val p hp, hne0, hne1, hne3, hne4, hne5] at h1
    have hT : decide (t.val < nB3 k) = true := decide_eq_true hlt_b
    have hF : decide (t.val < t.val) = false := decide_eq_false (Nat.lt_irrefl _)
    rw [hT, hF] at h1; simp at h1
  have nodup_lof : ∀ {α : Type} (n : Nat) (f : Fin n → α),
      (∀ i j : Fin n, f i = f j → i = j) → (listOfFin n f).Nodup := by
    intro α n f hinj; induction n with
    | zero => exact List.nodup_nil
    | succ m ih =>
      simp only [listOfFin]; rw [List.nodup_append]
      refine ⟨ih (fun i => f i.castSucc) (fun i j h => Fin.ext (by simpa using congrArg Fin.val (hinj i.castSucc j.castSucc h))),
        List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy; rw [List.mem_singleton] at hy; subst hy
      rcases (mem_listOfFin_iff3 _ _ _).mp hx with ⟨i, rfl⟩
      intro heq; exact Nat.ne_of_lt i.isLt (congrArg Fin.val (hinj i.castSucc (Fin.last m) heq))
  have hmap_lof : ∀ {α β : Type} (n : Nat) (f : Fin n → α) (g : α → β),
      (listOfFin n f).map g = listOfFin n (fun i => g (f i)) := by
    intro α β n f g; induction n with | zero => rfl | succ m ih => simp [listOfFin, ih]
  let trL3 : Fin 10 → Nat := fun a => match a.val with
    | 0 => 49 | 1 => 50 | 2 => 52 | 3 => 56 | 4 => 12 | 5 => 19 | 6 => 39 | 7 => 43 | 8 => 45 | _ => 46
  let trR3 : Fin 12 → Nat := fun b => match b.val with
    | 0 => 48 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 8 | 5 => 17 | 6 => 18 | 7 => 35 | 8 => 44 | 9 => 47 | 10 => 55 | _ => 59
  have hBaseL_inj : ∀ i j : Fin 10, sub3BaseL k i = sub3BaseL k j → i = j := by
    intro i j heq; have htr : trL3 i = trL3 j := by
      have := congrArg (baseTrace6Of3 k) heq; rw [sub3BaseL_trace, sub3BaseL_trace] at this; exact this
    have hdec : ∀ a b : Fin 10, trL3 a = trL3 b → a = b := by decide
    exact hdec i j htr
  have hBaseR_inj : ∀ i j : Fin 12, sub3BaseR k i = sub3BaseR k j → i = j := by
    intro i j heq; have htr : trR3 i = trR3 j := by
      have := congrArg (baseTrace6Of3 k) heq; rw [sub3BaseR_trace, sub3BaseR_trace] at this; exact this
    have hdec : ∀ a b : Fin 12, trR3 a = trR3 b → a = b := by decide
    exact hdec i j htr
  have hBaseL_ne_BaseR : ∀ (i : Fin 10) (j : Fin 12), sub3BaseL k i ≠ sub3BaseR k j := by
    intro i j heq; have htr : trL3 i = trR3 j := by
      have := congrArg (baseTrace6Of3 k) heq; rw [sub3BaseL_trace, sub3BaseR_trace] at this; exact this
    have hdec : ∀ (a : Fin 10) (b : Fin 12), trL3 a ≠ trR3 b := by decide
    exact hdec i j htr
  have hL_ne62 : ∀ i : Fin 10, baseTrace6Of3 k (sub3BaseL k i) ≠ 62 := fun i => by rw [sub3BaseL_trace]; revert i; decide
  have hL_ne59 : ∀ i : Fin 10, baseTrace6Of3 k (sub3BaseL k i) ≠ 59 := fun i => by rw [sub3BaseL_trace]; revert i; decide
  have hL_50 : ∀ i : Fin 10, baseTrace6Of3 k (sub3BaseL k i) = 50 → i = ⟨1, by decide⟩ := fun i h => by rw [sub3BaseL_trace] at h; revert i h; decide
  have hR_ne62 : ∀ j : Fin 12, baseTrace6Of3 k (sub3BaseR k j) ≠ 62 := fun j => by rw [sub3BaseR_trace]; revert j; decide
  have hR_ne50 : ∀ j : Fin 12, baseTrace6Of3 k (sub3BaseR k j) ≠ 50 := fun j => by rw [sub3BaseR_trace]; revert j; decide
  have hR_59 : ∀ j : Fin 12, baseTrace6Of3 k (sub3BaseR k j) = 59 → j = ⟨11, by decide⟩ := fun j h => by rw [sub3BaseR_trace] at h; revert j h; decide
  refine ⟨?_, hlen⟩
  unfold termsL3 termsR3; simp only [List.map_append, hmap_lof]
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]; refine ⟨?_, nodup_lof _ _ hStepCL_inj, ?_⟩
    · rw [List.nodup_append]; refine ⟨?_, nodup_lof _ _ hStepBL_inj, ?_⟩
      · rw [List.nodup_append]; refine ⟨nodup_lof _ _ hBaseL_inj, nodup_lof _ _ hStepAL_inj, ?_⟩
        intro x hx y hy heq; subst heq
        rcases (mem_listOfFin_iff3 _ _ _).mp hx with ⟨i, rfl⟩
        rcases (mem_listOfFin_iff3 _ _ _).mp hy with ⟨t, ht⟩
        exact hL_ne62 i (by rw [← ht, sub3StepAL_trace])
      · intro x hx y hy heq; subst heq
        rcases (mem_listOfFin_iff3 _ _ _).mp hy with ⟨t, ht⟩
        simp only [List.mem_append, mem_listOfFin_iff3] at hx
        rcases hx with ⟨i, rfl⟩ | ⟨tA, rfl⟩
        · have hi1 := hL_50 i (by rw [← ht, sub3StepBL_trace]); subst hi1; exact hBaseL1_ne_BL t ht.symm
        · have htr := congrArg (baseTrace6Of3 k) ht; rw [sub3StepBL_trace, sub3StepAL_trace] at htr; simp at htr
    · intro x hx y hy heq; subst heq
      rcases (mem_listOfFin_iff3 _ _ _).mp hy with ⟨t, ht⟩
      simp only [List.mem_append, mem_listOfFin_iff3] at hx
      rcases hx with (⟨i, rfl⟩ | ⟨tA, rfl⟩) | ⟨tB, rfl⟩
      · exact hL_ne59 i (by rw [← ht, sub3StepCL_trace])
      · have htr := congrArg (baseTrace6Of3 k) ht; rw [sub3StepCL_trace, sub3StepAL_trace] at htr; simp at htr
      · have htr := congrArg (baseTrace6Of3 k) ht; rw [sub3StepCL_trace, sub3StepBL_trace] at htr; simp at htr
  · rw [List.nodup_append]; refine ⟨?_, nodup_lof _ _ hStepCR_inj, ?_⟩
    · rw [List.nodup_append]; refine ⟨?_, nodup_lof _ _ hStepBR_inj, ?_⟩
      · rw [List.nodup_append]; refine ⟨nodup_lof _ _ hBaseR_inj, nodup_lof _ _ hStepAR_inj, ?_⟩
        intro x hx y hy heq; subst heq
        rcases (mem_listOfFin_iff3 _ _ _).mp hx with ⟨j, rfl⟩
        rcases (mem_listOfFin_iff3 _ _ _).mp hy with ⟨t, ht⟩
        exact hR_ne62 j (by rw [← ht, sub3StepAR_trace])
      · intro x hx y hy heq; subst heq
        rcases (mem_listOfFin_iff3 _ _ _).mp hy with ⟨t, ht⟩
        simp only [List.mem_append, mem_listOfFin_iff3] at hx
        rcases hx with ⟨j, rfl⟩ | ⟨tA, rfl⟩
        · exact hR_ne50 j (by rw [← ht, sub3StepBR_trace])
        · have htr := congrArg (baseTrace6Of3 k) ht; rw [sub3StepBR_trace, sub3StepAR_trace] at htr; simp at htr
    · intro x hx y hy heq; subst heq
      rcases (mem_listOfFin_iff3 _ _ _).mp hy with ⟨t, ht⟩
      simp only [List.mem_append, mem_listOfFin_iff3] at hx
      rcases hx with (⟨j, rfl⟩ | ⟨tA, rfl⟩) | ⟨tB, rfl⟩
      · have hj11 := hR_59 j (by rw [← ht, sub3StepCR_trace]); subst hj11; exact hBaseR11_ne_CR t ht.symm
      · have htr := congrArg (baseTrace6Of3 k) ht; rw [sub3StepCR_trace, sub3StepAR_trace] at htr; simp at htr
      · have htr := congrArg (baseTrace6Of3 k) ht; rw [sub3StepCR_trace, sub3StepBR_trace] at htr; simp at htr
  · intro x hx y hy heq; subst heq
    simp only [List.mem_append, mem_listOfFin_iff3] at hx hy
    rcases hx with ((⟨i, rfl⟩ | ⟨tA, rfl⟩) | ⟨tB, rfl⟩) | ⟨tC, rfl⟩
    · rcases hy with ((⟨j, hj⟩ | ⟨tA, htA⟩) | ⟨tB, htB⟩) | ⟨tC, htC⟩
      · exact hBaseL_ne_BaseR i j hj.symm
      · exact hL_ne62 i (by rw [← htA, sub3StepAR_trace])
      · have hi1 := hL_50 i (by rw [← htB, sub3StepBR_trace]); subst hi1; exact hBaseL1_ne_BR tB htB.symm
      · exact hL_ne59 i (by rw [← htC, sub3StepCR_trace])
    · rcases hy with ((⟨j, hj⟩ | ⟨tA', htA'⟩) | ⟨tB, htB⟩) | ⟨tC, htC⟩
      · exact hR_ne62 j (by rw [hj, sub3StepAL_trace])
      · exact hStepAL_ne_AR tA tA' htA'.symm
      · have htr := congrArg (baseTrace6Of3 k) htB; rw [sub3StepBR_trace, sub3StepAL_trace] at htr; simp at htr
      · have htr := congrArg (baseTrace6Of3 k) htC; rw [sub3StepCR_trace, sub3StepAL_trace] at htr; simp at htr
    · rcases hy with ((⟨j, hj⟩ | ⟨tA, htA⟩) | ⟨tB', htB'⟩) | ⟨tC, htC⟩
      · exact hR_ne50 j (by rw [hj, sub3StepBL_trace])
      · have htr := congrArg (baseTrace6Of3 k) htA; rw [sub3StepAR_trace, sub3StepBL_trace] at htr; simp at htr
      · exact hStepBL_ne_BR tB tB' htB'.symm
      · have htr := congrArg (baseTrace6Of3 k) htC; rw [sub3StepCR_trace, sub3StepBL_trace] at htr; simp at htr
    · rcases hy with ((⟨j, hj⟩ | ⟨tA, htA⟩) | ⟨tB, htB⟩) | ⟨tC', htC'⟩
      · have hj11 := hR_59 j (by rw [hj, sub3StepCL_trace]); subst hj11; exact hBaseR11_ne_CL tC hj
      · have htr := congrArg (baseTrace6Of3 k) htA; rw [sub3StepAR_trace, sub3StepCL_trace] at htr; simp at htr
      · have htr := congrArg (baseTrace6Of3 k) htB; rw [sub3StepBR_trace, sub3StepCL_trace] at htr; simp at htr
      · exact hStepCL_ne_CR tC tC' htC'.symm

end HECK24

end

end Papers.hec_ladder_facets
