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
# Family2Ladder1

Part of the Lean 4 formalization of `other/hec-ladder-facets` (Hexagon `2612.05294v1`).
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

universe u

/-! ## 1. Closed-Form Definitions and Exact Term Structure (`N = 6 + k`) -/

/-- Auxiliary definition `aCount2` in `Family2Ladder1`. -/
def aCount2 (k : Nat) : Nat := (k + 1) / 2
/-- Auxiliary definition `bCount2` in `Family2Ladder1`. -/
def bCount2 (k : Nat) : Nat := k / 2

theorem aCount2_add_bCount2 (k : Nat) : aCount2 k + bCount2 k = k := by
  unfold aCount2 bCount2; omega

/-- Maps each party in `Fin (6 + k + 1)` to its 2-ladder role:
    `0..5` = base parties `1..6`, `6` = `A`-ladder, `7` = `B`-ladder, `8` = purifier `O`. -/
def partyRole2 (k : Nat) (p : Fin (6 + k + 1)) : Fin 9 :=
  if h6 : p.val < 6 then ⟨p.val, by omega⟩
  else if p.val < 6 + k then
    if (p.val - 6) % 2 == 0 then ⟨6, by decide⟩ else ⟨7, by decide⟩
  else ⟨8, by decide⟩

/-- Auxiliary definition `isALadGe2` in `Family2Ladder1`. -/
def isALadGe2 (k t : Nat) (p : Fin (6 + k + 1)) : Bool :=
  decide (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 0 ∧ t ≤ (p.val - 6) / 2)

/-- Auxiliary definition `isBLadLt2` in `Family2Ladder1`. -/
def isBLadLt2 (k t : Nat) (p : Fin (6 + k + 1)) : Bool :=
  decide (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 < t)

/-- Auxiliary definition `isZRem2` in `Family2Ladder1`. -/
def isZRem2 (k t : Nat) (p : Fin (6 + k + 1)) : Bool :=
  (p.val == 4) || (p.val == 5) || isALadGe2 k t p

/-- Auxiliary definition `isBPre2` in `Family2Ladder1`. -/
def isBPre2 (k t : Nat) (p : Fin (6 + k + 1)) : Bool :=
  (p.val == 1) || isBLadLt2 k t p

/-- Auxiliary definition `isA2` in `Family2Ladder1`. -/
def isA2 (k : Nat) (p : Fin (6 + k + 1)) : Bool :=
  (p.val == 0) || isALadGe2 k 0 p

/-- Auxiliary definition `isB2` in `Family2Ladder1`. -/
def isB2 (k : Nat) (p : Fin (6 + k + 1)) : Bool :=
  (p.val == 1) || isBLadLt2 k (bCount2 k) p

/-- Auxiliary definition `w2BaseL` in `Family2Ladder1`. -/
def w2BaseL (i : Fin 10) : Nat :=
  if i.val == 5 then 2 else 1

/-- Auxiliary definition `sub2BaseL` in `Family2Ladder1`. -/
def sub2BaseL (k : Nat) (i : Fin 10) (p : Fin (6 + k + 1)) : Bool :=
  match i.val with
  | 0 => (p.val == 0) || isZRem2 k 0 p
  | 1 => (p.val == 1) || isZRem2 k 0 p
  | 2 => (p.val == 2) || isZRem2 k 0 p
  | 3 => (p.val == 3) || isZRem2 k 0 p
  | 4 => (p.val == 2) || (p.val == 3)
  | 5 => isA2 k p || isB2 k p || (p.val == 4)
  | 6 => isA2 k p || isB2 k p || (p.val == 2) || (p.val == 5)
  | 7 => isA2 k p || isB2 k p || (p.val == 3) || (p.val == 5)
  | 8 => isA2 k p || (p.val == 2) || (p.val == 3) || (p.val == 5)
  | _ => isB2 k p || (p.val == 2) || (p.val == 3) || (p.val == 5)

/-- Auxiliary definition `w2BaseR` in `Family2Ladder1`. -/
def w2BaseR (j : Fin 12) : Nat :=
  if j.val == 0 || j.val == 8 then 2 else 1

/-- Auxiliary definition `sub2BaseR` in `Family2Ladder1`. -/
def sub2BaseR (k : Nat) (j : Fin 12) (p : Fin (6 + k + 1)) : Bool :=
  match j.val with
  | 0 => isZRem2 k 0 p
  | 1 => isA2 k p
  | 2 => isB2 k p
  | 3 => p.val == 2
  | 4 => p.val == 3
  | 5 => isA2 k p || (p.val == 4)
  | 6 => isB2 k p || (p.val == 4)
  | 7 => isA2 k p || isB2 k p || (p.val == 5)
  | 8 => (p.val == 2) || (p.val == 3) || (p.val == 5)
  | 9 => isA2 k p || isB2 k p || (p.val == 2) || (p.val == 3) || (p.val == 5)
  | 10 => isA2 k p || isB2 k p || (p.val == 2) || (p.val == 4) || (p.val == 5)
  | _ => isA2 k p || isB2 k p || (p.val == 3) || (p.val == 4) || (p.val == 5)

/-- Auxiliary definition `sub2StepAL` in `Family2Ladder1`. -/
def sub2StepAL (k : Nat) (t : Fin (aCount2 k)) (p : Fin (6 + k + 1)) : Bool :=
  isZRem2 k (t.val + 1) p || isBPre2 k t.val p || (p.val == 2) || (p.val == 3)

/-- Auxiliary definition `sub2StepBL` in `Family2Ladder1`. -/
def sub2StepBL (k : Nat) (t : Fin (bCount2 k)) (p : Fin (6 + k + 1)) : Bool :=
  isZRem2 k (t.val + 1) p || isBPre2 k (t.val + 1) p

/-- Auxiliary definition `sub2StepAR` in `Family2Ladder1`. -/
def sub2StepAR (k : Nat) (t : Fin (aCount2 k)) (p : Fin (6 + k + 1)) : Bool :=
  isZRem2 k t.val p || isBPre2 k t.val p || (p.val == 2) || (p.val == 3)

/-- Auxiliary definition `sub2StepBR` in `Family2Ladder1`. -/
def sub2StepBR (k : Nat) (t : Fin (bCount2 k)) (p : Fin (6 + k + 1)) : Bool :=
  isZRem2 k (t.val + 1) p || isBPre2 k t.val p

/-- Auxiliary definition `termsL2` in `Family2Ladder1`. -/
def termsL2 (k : Nat) : List (Nat × (Fin (6 + k + 1) → Bool)) :=
  listOfFin 10 (fun i => (w2BaseL i, sub2BaseL k i)) ++
  listOfFin (aCount2 k) (fun t => (1, sub2StepAL k t)) ++
  listOfFin (bCount2 k) (fun t => (1, sub2StepBL k t))

/-- Auxiliary definition `termsR2` in `Family2Ladder1`. -/
def termsR2 (k : Nat) : List (Nat × (Fin (6 + k + 1) → Bool)) :=
  listOfFin 12 (fun j => (w2BaseR j, sub2BaseR k j)) ++
  listOfFin (aCount2 k) (fun t => (1, sub2StepAR k t)) ++
  listOfFin (bCount2 k) (fun t => (1, sub2StepBR k t))

/-- Auxiliary definition `closedFormLHS2` in `Family2Ladder1`. -/
def closedFormLHS2 {W : Type u} [Zero W] [Add W] (k : Nat) (S : (Fin (6 + k + 1) → Bool) → W) : W :=
  evalWeightedTerms S (termsL2 k)

/-- Auxiliary definition `closedFormRHS2` in `Family2Ladder1`. -/
def closedFormRHS2 {W : Type u} [Zero W] [Add W] (k : Nat) (S : (Fin (6 + k + 1) → Bool) → W) : W :=
  evalWeightedTerms S (termsR2 k)

/-- Net physical-subsystem coefficient vector `Q^{(2)}_{6+k}` on `Fin (6 + k) → Bool`. -/
def physNetCoeff2 (k : Nat) (A : Fin (6 + k) → Bool) : Int :=
  Int.ofNat (coeffOf subsetEqBool (termsL2 k) (extendPhys A)) -
  Int.ofNat (coeffOf subsetEqBool (termsR2 k) (extendPhys A))

theorem listOfFin_length {α : Type} (n : Nat) (f : Fin n → α) : (listOfFin n f).length = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [listOfFin, ih]

theorem getElem_listOfFin {α : Type} (n : Nat) (f : Fin n → α) (idx : Nat)
    (hidx : idx < (listOfFin n f).length) :
    (listOfFin n f)[idx]'hidx = f ⟨idx, by rw [listOfFin_length] at hidx; exact hidx⟩ := by
  induction n with
  | zero => simp [listOfFin] at hidx
  | succ n' ihn =>
    have hidx' : idx < n' + 1 := by rw [listOfFin_length] at hidx; exact hidx
    simp only [listOfFin]
    by_cases h : idx < n'
    · rw [List.getElem_append_left (by rw [listOfFin_length]; exact h)]
      exact ihn (fun j => f j.castSucc) (by rw [listOfFin_length]; exact h)
    · rw [List.getElem_append_right (by rw [listOfFin_length]; omega)]
      have heq : idx - (listOfFin n' (fun j => f j.castSucc)).length = 0 := by
        rw [listOfFin_length]; omega
      simp only [heq, List.getElem_singleton]
      congr 1; apply Fin.ext; dsimp; omega

theorem mem_listOfFin_iff {α : Type} (n : Nat) (f : Fin n → α) (x : α) :
    x ∈ listOfFin n f ↔ ∃ i : Fin n, f i = x := by
  induction n with
  | zero =>
    simp only [listOfFin, List.not_mem_nil, false_iff]
    rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    simp only [listOfFin, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi⟩ | rfl)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last m, rfl⟩
    · rintro ⟨i, rfl⟩
      refine Fin.lastCases ?_ ?_ i
      · exact Or.inr rfl
      · intro j; exact Or.inl ⟨j, rfl⟩

theorem family2_termsL_length (k : Nat) : (termsL2 k).length = 10 + k := by
  unfold termsL2
  simp only [List.length_append, listOfFin_length]
  have := aCount2_add_bCount2 k; omega

theorem family2_termsR_length (k : Nat) : (termsR2 k).length = 12 + k := by
  unfold termsR2
  simp only [List.length_append, listOfFin_length]
  have := aCount2_add_bCount2 k; omega

theorem family2_purifier_false (k : Nat) :
    (∀ e ∈ termsL2 k, e.2 (Fin.last (6 + k)) = false) ∧
    (∀ e ∈ termsR2 k, e.2 (Fin.last (6 + k)) = false) := by
  have hne0 : (6 + k == 0) = false := beq_false_of_ne (by omega)
  have hne1 : (6 + k == 1) = false := beq_false_of_ne (by omega)
  have hne2 : (6 + k == 2) = false := beq_false_of_ne (by omega)
  have hne3 : (6 + k == 3) = false := beq_false_of_ne (by omega)
  have hne4 : (6 + k == 4) = false := beq_false_of_ne (by omega)
  have hne5 : (6 + k == 5) = false := beq_false_of_ne (by omega)
  have hAL : ∀ t, isALadGe2 k t (Fin.last (6 + k)) = false := by
    intro t; unfold isALadGe2; simp
  have hBL : ∀ t, isBLadLt2 k t (Fin.last (6 + k)) = false := by
    intro t; unfold isBLadLt2; simp
  have hZ : ∀ t, isZRem2 k t (Fin.last (6 + k)) = false := by
    intro t; unfold isZRem2; simp [hAL, hne4, hne5]
  have hBp : ∀ t, isBPre2 k t (Fin.last (6 + k)) = false := by
    intro t; unfold isBPre2; simp [hBL, hne1]
  have hA : isA2 k (Fin.last (6 + k)) = false := by
    unfold isA2; simp [hAL, hne0]
  have hB : isB2 k (Fin.last (6 + k)) = false := by
    unfold isB2; simp [hBL, hne1]
  constructor
  · intro e he
    unfold termsL2 at he
    simp only [List.mem_append, mem_listOfFin_iff] at he
    rcases he with (⟨i, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩
    · rcases i with ⟨iv, hiv⟩; match iv with
      | 0 => simp [sub2BaseL, hZ, hne0]
      | 1 => simp [sub2BaseL, hZ, hne1]
      | 2 => simp [sub2BaseL, hZ, hne2]
      | 3 => simp [sub2BaseL, hZ, hne3]
      | 4 => simp [sub2BaseL, hne2, hne3]
      | 5 => simp [sub2BaseL, hA, hB, hne4]
      | 6 => simp [sub2BaseL, hA, hB, hne2, hne5]
      | 7 => simp [sub2BaseL, hA, hB, hne3, hne5]
      | 8 => simp [sub2BaseL, hA, hne2, hne3, hne5]
      | 9 => simp [sub2BaseL, hB, hne2, hne3, hne5]
      | m + 10 => omega
    · simp [sub2StepAL, hZ, hBp, hne2, hne3]
    · simp [sub2StepBL, hZ, hBp]
  · intro e he
    unfold termsR2 at he
    simp only [List.mem_append, mem_listOfFin_iff] at he
    rcases he with (⟨j, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩
    · rcases j with ⟨jv, hjv⟩; match jv with
      | 0 => simp [sub2BaseR, hZ]
      | 1 => simp [sub2BaseR, hA]
      | 2 => simp [sub2BaseR, hB]
      | 3 => simp [sub2BaseR, hne2]
      | 4 => simp [sub2BaseR, hne3]
      | 5 => simp [sub2BaseR, hA, hne4]
      | 6 => simp [sub2BaseR, hB, hne4]
      | 7 => simp [sub2BaseR, hA, hB, hne5]
      | 8 => simp [sub2BaseR, hne2, hne3, hne5]
      | 9 => simp [sub2BaseR, hA, hB, hne2, hne3, hne5]
      | 10 => simp [sub2BaseR, hA, hB, hne2, hne4, hne5]
      | 11 => simp [sub2BaseR, hA, hB, hne3, hne4, hne5]
      | m + 12 => omega
    · simp [sub2StepAR, hZ, hBp, hne2, hne3]
    · simp [sub2StepBR, hZ, hBp]

theorem isALadGe2_base (k t : Nat) (p : Fin (6 + k + 1)) (h6 : p.val < 6) :
    isALadGe2 k t p = false := by unfold isALadGe2; simp; omega

theorem isBLadLt2_base (k t : Nat) (p : Fin (6 + k + 1)) (h6 : p.val < 6) :
    isBLadLt2 k t p = false := by unfold isBLadLt2; simp; omega

theorem isALadGe2_atA (k t s : Nat) (p : Fin (6 + k + 1)) (hp : p.val = 6 + 2 * s) (hs : 6 + 2 * s < 6 + k) :
    isALadGe2 k t p = decide (t ≤ s) := by
  unfold isALadGe2; apply decide_eq_decide.mpr; constructor <;> (intro h; omega)

theorem isALadGe2_atB (k t s : Nat) (p : Fin (6 + k + 1)) (hp : p.val = 6 + 2 * s + 1) (_hs : 6 + 2 * s + 1 < 6 + k) :
    isALadGe2 k t p = false := by
  unfold isALadGe2; apply decide_eq_false; intro h; omega

theorem isBLadLt2_atA (k t s : Nat) (p : Fin (6 + k + 1)) (hp : p.val = 6 + 2 * s) (_hs : 6 + 2 * s < 6 + k) :
    isBLadLt2 k t p = false := by
  unfold isBLadLt2; apply decide_eq_false; intro h; omega

theorem isBLadLt2_atB (k t s : Nat) (p : Fin (6 + k + 1)) (hp : p.val = 6 + 2 * s + 1) (hs : 6 + 2 * s + 1 < 6 + k) :
    isBLadLt2 k t p = decide (s < t) := by
  unfold isBLadLt2; apply decide_eq_decide.mpr; constructor <;> (intro h; omega)

theorem evalPhys_physNetCoeff2 (k : Nat) (S : (Fin (6 + k + 1) → Bool) → Int) :
    evalPhys (physNetCoeff2 k) S = closedFormLHS2 k S - closedFormRHS2 k S := by
  unfold physNetCoeff2 closedFormLHS2 closedFormRHS2
  rw [evalPhys_sub_left_fn,
      evalPhys_coeffOf_eq (termsL2 k) (family2_purifier_false k).1 S,
      evalPhys_coeffOf_eq (termsR2 k) (family2_purifier_false k).2 S]

/-! ### Exact Primitivity (`gcd = 1`), Empty-Set Vanishing, and Exact `nnz = 22 + 2k` Support -/

theorem physNetCoeff2_empty (k : Nat) : physNetCoeff2 k (fun _ => false) = 0 := by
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
        | false => rfl
        | true => exact False.elim (hdiff ((subsetEqBool_eq_true_iff _ _).mp h))
      simp [coeffOf, hbf, ih (fun e he => hne e (.tail _ he))]
  have hneL : ∀ e ∈ termsL2 k, ∃ p, e.2 p = true := by
    intro e he; unfold termsL2 at he; simp only [List.mem_append, mem_listOfFin_iff] at he
    rcases he with (⟨⟨iv, hiv⟩, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩
    · match iv with
      | 0 => exact ⟨⟨0, by omega⟩, by simp [sub2BaseL]⟩
      | 1 => exact ⟨⟨1, by omega⟩, by simp [sub2BaseL]⟩
      | 2 => exact ⟨⟨2, by omega⟩, by simp [sub2BaseL]⟩
      | 3 => exact ⟨⟨3, by omega⟩, by simp [sub2BaseL]⟩
      | 4 => exact ⟨⟨2, by omega⟩, by simp [sub2BaseL]⟩
      | 5 => exact ⟨⟨4, by omega⟩, by simp [sub2BaseL]⟩
      | 6 => exact ⟨⟨2, by omega⟩, by simp [sub2BaseL]⟩
      | 7 => exact ⟨⟨3, by omega⟩, by simp [sub2BaseL]⟩
      | 8 => exact ⟨⟨2, by omega⟩, by simp [sub2BaseL]⟩
      | 9 => exact ⟨⟨2, by omega⟩, by simp [sub2BaseL]⟩
      | m + 10 => omega
    · exact ⟨⟨2, by omega⟩, by simp [sub2StepAL]⟩
    · exact ⟨⟨4, by omega⟩, by simp [sub2StepBL, isZRem2]⟩
  have hneR : ∀ e ∈ termsR2 k, ∃ p, e.2 p = true := by
    intro e he; unfold termsR2 at he; simp only [List.mem_append, mem_listOfFin_iff] at he
    rcases he with (⟨⟨jv, hjv⟩, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩
    · match jv with
      | 0 => exact ⟨⟨4, by omega⟩, by simp [sub2BaseR, isZRem2]⟩
      | 1 => exact ⟨⟨0, by omega⟩, by simp [sub2BaseR, isA2]⟩
      | 2 => exact ⟨⟨1, by omega⟩, by simp [sub2BaseR, isB2]⟩
      | 3 => exact ⟨⟨2, by omega⟩, by simp [sub2BaseR]⟩
      | 4 => exact ⟨⟨3, by omega⟩, by simp [sub2BaseR]⟩
      | 5 => exact ⟨⟨4, by omega⟩, by simp [sub2BaseR]⟩
      | 6 => exact ⟨⟨4, by omega⟩, by simp [sub2BaseR]⟩
      | 7 => exact ⟨⟨5, by omega⟩, by simp [sub2BaseR]⟩
      | 8 => exact ⟨⟨2, by omega⟩, by simp [sub2BaseR]⟩
      | 9 => exact ⟨⟨2, by omega⟩, by simp [sub2BaseR]⟩
      | 10 => exact ⟨⟨2, by omega⟩, by simp [sub2BaseR]⟩
      | 11 => exact ⟨⟨3, by omega⟩, by simp [sub2BaseR]⟩
      | m + 12 => omega
    · exact ⟨⟨2, by omega⟩, by simp [sub2StepAR]⟩
    · exact ⟨⟨4, by omega⟩, by simp [sub2StepBR, isZRem2]⟩
  unfold physNetCoeff2
  rw [hzero (termsL2 k) hneL, hzero (termsR2 k) hneR]
  rfl

/-- Base 6-party signature mask of a subset `X : Fin (6 + k + 1) → Bool`. -/
def baseTrace6 (k : Nat) (X : Fin (6 + k + 1) → Bool) : Nat :=
  (if X ⟨0, by omega⟩ then 1 else 0) +
  (if X ⟨1, by omega⟩ then 2 else 0) +
  (if X ⟨2, by omega⟩ then 4 else 0) +
  (if X ⟨3, by omega⟩ then 8 else 0) +
  (if X ⟨4, by omega⟩ then 16 else 0) +
  (if X ⟨5, by omega⟩ then 32 else 0)

theorem sub2BaseL_trace (k : Nat) (i : Fin 10) :
    baseTrace6 k (sub2BaseL k i) =
      match i.val with
      | 0 => 49 | 1 => 50 | 2 => 52 | 3 => 56 | 4 => 12
      | 5 => 19 | 6 => 39 | 7 => 43 | 8 => 45 | _ => 46 := by
  unfold baseTrace6 sub2BaseL isZRem2 isA2 isB2 isALadGe2 isBLadLt2
  rcases i with ⟨iv, hiv⟩
  match iv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl | m + 10 => omega

theorem sub2BaseR_trace (k : Nat) (j : Fin 12) :
    baseTrace6 k (sub2BaseR k j) =
      match j.val with
      | 0 => 48 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 8 | 5 => 17
      | 6 => 18 | 7 => 35 | 8 => 44 | 9 => 47 | 10 => 55 | _ => 59 := by
  unfold baseTrace6 sub2BaseR isZRem2 isA2 isB2 isALadGe2 isBLadLt2
  rcases j with ⟨jv, hjv⟩
  match jv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl | m + 12 => omega

theorem sub2StepAL_trace (k : Nat) (t : Fin (aCount2 k)) :
    baseTrace6 k (sub2StepAL k t) = 62 := by
  unfold baseTrace6 sub2StepAL isZRem2 isBPre2 isALadGe2 isBLadLt2; rfl

theorem sub2StepAR_trace (k : Nat) (t : Fin (aCount2 k)) :
    baseTrace6 k (sub2StepAR k t) = 62 := by
  unfold baseTrace6 sub2StepAR isZRem2 isBPre2 isALadGe2 isBLadLt2; rfl

theorem sub2StepBL_trace (k : Nat) (t : Fin (bCount2 k)) :
    baseTrace6 k (sub2StepBL k t) = 50 := by
  unfold baseTrace6 sub2StepBL isZRem2 isBPre2 isALadGe2 isBLadLt2; rfl

theorem sub2StepBR_trace (k : Nat) (t : Fin (bCount2 k)) :
    baseTrace6 k (sub2StepBR k t) = 50 := by
  unfold baseTrace6 sub2StepBR isZRem2 isBPre2 isALadGe2 isBLadLt2; rfl

theorem coeffOf_eq_zero_of_ne {P : Nat}
    (L : List (Nat × (Fin P → Bool))) (X : Fin P → Bool)
    (hne : ∀ e ∈ L, e.2 ≠ X) :
    coeffOf subsetEqBool L X = 0 := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, Y⟩
    have hYX : Y ≠ X := hne (c, Y) (.head tl)
    have hbf : subsetEqBool Y X = false := by
      cases h : subsetEqBool Y X with
      | false => rfl
      | true => exact False.elim (hYX ((subsetEqBool_eq_true_iff _ _).mp h))
    simp [coeffOf, hbf, ih (fun e he => hne e (.tail _ he))]

/-- The canonical subsystem `S(34)` (`sub2BaseL k 4`, trace `12`) appears with net coefficient `+1`. -/
def primSub2 (k : Nat) : Fin (6 + k) → Bool :=
  initBoolVec (sub2BaseL k ⟨4, by decide⟩)

theorem physNetCoeff2_primSub2 (k : Nat) : physNetCoeff2 k (primSub2 k) = 1 := by
  have hExt : extendPhys (primSub2 k) = sub2BaseL k ⟨4, by decide⟩ := by
    funext p; unfold primSub2 extendPhys consBoolVec initBoolVec
    refine Fin.lastCases ?_ ?_ p
    · have hpur := (family2_purifier_false k).1 (1, sub2BaseL k ⟨4, by decide⟩)
        (by unfold termsL2; simp only [List.mem_append, mem_listOfFin_iff]; exact Or.inl (Or.inl ⟨⟨4, by decide⟩, rfl⟩))
      simpa using hpur.symm
    · intro i; simp
  unfold physNetCoeff2
  rw [hExt]
  have hR0 : coeffOf subsetEqBool (termsR2 k) (sub2BaseL k ⟨4, by decide⟩) = 0 := by
    apply coeffOf_eq_zero_of_ne; intro e he heq
    have htr := congrArg (baseTrace6 k) heq
    rw [sub2BaseL_trace] at htr
    unfold termsR2 at he; simp only [List.mem_append, mem_listOfFin_iff] at he
    rcases he with (⟨⟨jv, hjv⟩, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩
    · rw [sub2BaseR_trace] at htr; match jv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => simp at htr | m + 12 => omega
    · rw [sub2StepAR_trace] at htr; simp at htr
    · rw [sub2StepBR_trace] at htr; simp at htr
  have hL_stepA : coeffOf subsetEqBool (listOfFin (aCount2 k) (fun t => (1, sub2StepAL k t))) (sub2BaseL k ⟨4, by decide⟩) = 0 := by
    apply coeffOf_eq_zero_of_ne; intro e he heq
    rcases (mem_listOfFin_iff _ _ _).mp he with ⟨t, rfl⟩
    have htr := congrArg (baseTrace6 k) heq; rw [sub2StepAL_trace, sub2BaseL_trace] at htr; simp at htr
  have hL_stepB : coeffOf subsetEqBool (listOfFin (bCount2 k) (fun t => (1, sub2StepBL k t))) (sub2BaseL k ⟨4, by decide⟩) = 0 := by
    apply coeffOf_eq_zero_of_ne; intro e he heq
    rcases (mem_listOfFin_iff _ _ _).mp he with ⟨t, rfl⟩
    have htr := congrArg (baseTrace6 k) heq; rw [sub2StepBL_trace, sub2BaseL_trace] at htr; simp at htr
  have hL_base : coeffOf subsetEqBool (listOfFin 10 (fun i => (w2BaseL i, sub2BaseL k i))) (sub2BaseL k ⟨4, by decide⟩) = 1 := by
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
        (if subsetEqBool (sub2BaseL k i) (sub2BaseL k ⟨4, by decide⟩) then w2BaseL i else 0) =
          (if i == ⟨4, by decide⟩ then 1 else 0) := by
      intro i
      by_cases hi : i = ⟨4, by decide⟩
      · subst hi; rw [(subsetEqBool_eq_true_iff _ _).mpr rfl]; rfl
      · have hbf : subsetEqBool (sub2BaseL k i) (sub2BaseL k ⟨4, by decide⟩) = false := by
          cases h : subsetEqBool (sub2BaseL k i) (sub2BaseL k ⟨4, by decide⟩) with
          | false => rfl
          | true =>
            have htr := congrArg (baseTrace6 k) ((subsetEqBool_eq_true_iff _ _).mp h)
            rw [sub2BaseL_trace, sub2BaseL_trace] at htr
            rcases i with ⟨iv, hiv⟩
            match iv with
            | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 => simp at htr
            | 4 => exact False.elim (hi rfl)
            | m + 10 => omega
        rw [hbf, beq_false_of_ne hi]; rfl
    rw [sumFin_congr 10 _ _ hpt, sumFin_ite_eq ⟨4, by decide⟩ (fun _ => 1)]
  unfold termsL2
  rw [coeffOf_append, coeffOf_append, hL_base, hL_stepA, hL_stepB, hR0]
  rfl

/-- Exact `ℤ`-primitivity (`gcd = 1`): only `±1` divides all coefficients of `physNetCoeff2 k`. -/
theorem family2_primitive (k : Nat) (d : Int) (hd : ∀ A, d ∣ physNetCoeff2 k A) :
    d = 1 ∨ d = -1 := by
  have h1 : d ∣ (1 : Int) := by rw [← physNetCoeff2_primSub2 k]; exact hd (primSub2 k)
  rcases h1 with ⟨m, hm⟩
  have hpos : d = 1 ∨ d = -1 := by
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
      · have hdn : d ≤ -1 := by omega
        have hm1 : m ≤ -1 := by
          apply Decidable.byContradiction; intro h; have : 0 ≤ m := by omega
          have := Int.mul_nonpos_of_nonpos_of_nonneg (show d ≤ 0 by omega) this; omega
        have hdm : -d ≤ 1 := by
          apply Decidable.byContradiction; intro h; have : 2 ≤ -d := by omega
          have : 1 ≤ -m := by omega
          have hmul := Int.mul_le_mul ‹2 ≤ -d› ‹1 ≤ -m› (by omega) (by omega)
          have heq : (-d) * (-m) = d * m := by rw [Int.neg_mul_neg]
          omega
        right; omega
  exact hpos

/-- All `22 + 2k` terms of `termsL2 k ++ termsR2 k` are pairwise distinct (hence `nnz = 22 + 2k` with zero cancellation). -/
theorem family2_terms_pairwise_distinct (k : Nat) :
    ((termsL2 k ++ termsR2 k).map Prod.snd).Nodup ∧
    ((termsL2 k ++ termsR2 k).map Prod.snd).length = 22 + 2 * k := by
  have hlen : ((termsL2 k ++ termsR2 k).map Prod.snd).length = 22 + 2 * k := by
    simp only [List.length_map, List.length_append, family2_termsL_length, family2_termsR_length]; omega
  -- Helper lemmas separating every pair of terms with identical `baseTrace6`:
  have hStepAL_inj : ∀ t1 t2 : Fin (aCount2 k), sub2StepAL k t1 = sub2StepAL k t2 → t1 = t2 := by
    intro t1 t2 heq
    apply Decidable.byContradiction; intro hne
    have hlt_or : t1.val < t2.val ∨ t2.val < t1.val := by
      have : t1.val ≠ t2.val := fun h => hne (Fin.ext h); omega
    rcases hlt_or with hlt | hlt
    · have hlt_k : 6 + 2 * t1.val + 1 < 6 + k := by unfold aCount2 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 2 * t1.val + 1, by omega⟩
      have h1 := congrFun heq p
      have hp : p.val = 6 + 2 * t1.val + 1 := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
      have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub2StepAL isZRem2 isBPre2 at h1
      rw [isALadGe2_atB k _ t1.val p hp hlt_k, isALadGe2_atB k _ t1.val p hp hlt_k,
          isBLadLt2_atB k _ t1.val p hp hlt_k, isBLadLt2_atB k _ t1.val p hp hlt_k,
          hne1, hne2, hne3, hne4, hne5] at h1
      have hF : decide (t1.val < t1.val) = false := decide_eq_false (Nat.lt_irrefl _)
      have hT : decide (t1.val < t2.val) = true := decide_eq_true hlt
      rw [hF, hT] at h1; simp at h1
    · have hlt_k : 6 + 2 * t2.val + 1 < 6 + k := by unfold aCount2 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 2 * t2.val + 1, by omega⟩
      have h1 := congrFun heq p
      have hp : p.val = 6 + 2 * t2.val + 1 := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
      have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub2StepAL isZRem2 isBPre2 at h1
      rw [isALadGe2_atB k _ t2.val p hp hlt_k, isALadGe2_atB k _ t2.val p hp hlt_k,
          isBLadLt2_atB k _ t2.val p hp hlt_k, isBLadLt2_atB k _ t2.val p hp hlt_k,
          hne1, hne2, hne3, hne4, hne5] at h1
      have hF : decide (t2.val < t2.val) = false := decide_eq_false (Nat.lt_irrefl _)
      have hT : decide (t2.val < t1.val) = true := decide_eq_true hlt
      rw [hF, hT] at h1; simp at h1
  have hStepAR_inj : ∀ t1 t2 : Fin (aCount2 k), sub2StepAR k t1 = sub2StepAR k t2 → t1 = t2 := by
    intro t1 t2 heq
    apply Decidable.byContradiction; intro hne
    have hlt_or : t1.val < t2.val ∨ t2.val < t1.val := by
      have : t1.val ≠ t2.val := fun h => hne (Fin.ext h); omega
    rcases hlt_or with hlt | hlt
    · have hlt_k : 6 + 2 * t1.val < 6 + k := by unfold aCount2 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 2 * t1.val, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 2 * t1.val := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
      have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub2StepAR isZRem2 isBPre2 at h1
      rw [isALadGe2_atA k _ t1.val p hp hlt_k, isALadGe2_atA k _ t1.val p hp hlt_k,
          isBLadLt2_atA k _ t1.val p hp hlt_k, isBLadLt2_atA k _ t1.val p hp hlt_k,
          hne1, hne2, hne3, hne4, hne5] at h1
      have hT : decide (t1.val ≤ t1.val) = true := decide_eq_true (Nat.le_refl _)
      have hF : decide (t2.val ≤ t1.val) = false := decide_eq_false (by omega)
      rw [hT, hF] at h1; simp at h1
    · have hlt_k : 6 + 2 * t2.val < 6 + k := by unfold aCount2 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 2 * t2.val, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 2 * t2.val := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
      have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub2StepAR isZRem2 isBPre2 at h1
      rw [isALadGe2_atA k _ t2.val p hp hlt_k, isALadGe2_atA k _ t2.val p hp hlt_k,
          isBLadLt2_atA k _ t2.val p hp hlt_k, isBLadLt2_atA k _ t2.val p hp hlt_k,
          hne1, hne2, hne3, hne4, hne5] at h1
      have hT : decide (t2.val ≤ t2.val) = true := decide_eq_true (Nat.le_refl _)
      have hF : decide (t1.val ≤ t2.val) = false := decide_eq_false (by omega)
      rw [hT, hF] at h1; simp at h1
  have hStepAL_ne_AR : ∀ t1 t2 : Fin (aCount2 k), sub2StepAL k t1 ≠ sub2StepAR k t2 := by
    intro t1 t2 heq
    by_cases hteq : t1.val = t2.val
    · have hlt_k : 6 + 2 * t1.val < 6 + k := by unfold aCount2 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 2 * t1.val, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 2 * t1.val := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
      have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub2StepAL sub2StepAR isZRem2 isBPre2 at h1
      rw [isALadGe2_atA k _ t1.val p hp hlt_k, isALadGe2_atA k _ t1.val p hp hlt_k,
          isBLadLt2_atA k _ t1.val p hp hlt_k, isBLadLt2_atA k _ t1.val p hp hlt_k,
          hne1, hne2, hne3, hne4, hne5] at h1
      have hF : decide (t1.val + 1 ≤ t1.val) = false := decide_eq_false (by omega)
      have hT : decide (t2.val ≤ t1.val) = true := decide_eq_true (by omega)
      rw [hF, hT] at h1; simp at h1
    · by_cases hlt : t1.val < t2.val
      · have hlt_k : 6 + 2 * t1.val + 1 < 6 + k := by unfold aCount2 at *; omega
        let p : Fin (6 + k + 1) := ⟨6 + 2 * t1.val + 1, by omega⟩
        have h1 := congrFun heq p; have hp : p.val = 6 + 2 * t1.val + 1 := rfl
        have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
        have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
        have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
        have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
        have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
        unfold sub2StepAL sub2StepAR isZRem2 isBPre2 at h1
        rw [isALadGe2_atB k _ t1.val p hp hlt_k, isALadGe2_atB k _ t1.val p hp hlt_k,
            isBLadLt2_atB k _ t1.val p hp hlt_k, isBLadLt2_atB k _ t1.val p hp hlt_k,
            hne1, hne2, hne3, hne4, hne5] at h1
        have hF : decide (t1.val < t1.val) = false := decide_eq_false (Nat.lt_irrefl _)
        have hT : decide (t1.val < t2.val) = true := decide_eq_true hlt
        rw [hF, hT] at h1; simp at h1
      · have hlt_k : 6 + 2 * t2.val + 1 < 6 + k := by unfold aCount2 at *; omega
        let p : Fin (6 + k + 1) := ⟨6 + 2 * t2.val + 1, by omega⟩
        have h1 := congrFun heq p; have hp : p.val = 6 + 2 * t2.val + 1 := rfl
        have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
        have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
        have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
        have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
        have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
        unfold sub2StepAL sub2StepAR isZRem2 isBPre2 at h1
        rw [isALadGe2_atB k _ t2.val p hp hlt_k, isALadGe2_atB k _ t2.val p hp hlt_k,
            isBLadLt2_atB k _ t2.val p hp hlt_k, isBLadLt2_atB k _ t2.val p hp hlt_k,
            hne1, hne2, hne3, hne4, hne5] at h1
        have hT : decide (t2.val < t1.val) = true := decide_eq_true (by omega)
        have hF : decide (t2.val < t2.val) = false := decide_eq_false (Nat.lt_irrefl _)
        rw [hT, hF] at h1; simp at h1
  have hStepBL_inj : ∀ t1 t2 : Fin (bCount2 k), sub2StepBL k t1 = sub2StepBL k t2 → t1 = t2 := by
    intro t1 t2 heq
    apply Decidable.byContradiction; intro hne
    have hlt_or : t1.val < t2.val ∨ t2.val < t1.val := by
      have : t1.val ≠ t2.val := fun h => hne (Fin.ext h); omega
    rcases hlt_or with hlt | hlt
    · have hlt_k : 6 + 2 * t2.val + 1 < 6 + k := by unfold bCount2 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 2 * t2.val + 1, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 2 * t2.val + 1 := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub2StepBL isZRem2 isBPre2 at h1
      rw [isALadGe2_atB k _ t2.val p hp hlt_k, isALadGe2_atB k _ t2.val p hp hlt_k,
          isBLadLt2_atB k _ t2.val p hp hlt_k, isBLadLt2_atB k _ t2.val p hp hlt_k,
          hne1, hne4, hne5] at h1
      have hF : decide (t2.val < t1.val + 1) = false := decide_eq_false (by omega)
      have hT : decide (t2.val < t2.val + 1) = true := decide_eq_true (by omega)
      rw [hF, hT] at h1; simp at h1
    · have hlt_k : 6 + 2 * t1.val + 1 < 6 + k := by unfold bCount2 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 2 * t1.val + 1, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 2 * t1.val + 1 := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub2StepBL isZRem2 isBPre2 at h1
      rw [isALadGe2_atB k _ t1.val p hp hlt_k, isALadGe2_atB k _ t1.val p hp hlt_k,
          isBLadLt2_atB k _ t1.val p hp hlt_k, isBLadLt2_atB k _ t1.val p hp hlt_k,
          hne1, hne4, hne5] at h1
      have hT : decide (t1.val < t1.val + 1) = true := decide_eq_true (by omega)
      have hF : decide (t1.val < t2.val + 1) = false := decide_eq_false (by omega)
      rw [hT, hF] at h1; simp at h1
  have hStepBR_inj : ∀ t1 t2 : Fin (bCount2 k), sub2StepBR k t1 = sub2StepBR k t2 → t1 = t2 := by
    intro t1 t2 heq
    apply Decidable.byContradiction; intro hne
    have hlt_or : t1.val < t2.val ∨ t2.val < t1.val := by
      have : t1.val ≠ t2.val := fun h => hne (Fin.ext h); omega
    rcases hlt_or with hlt | hlt
    · have hlt_k : 6 + 2 * t1.val + 1 < 6 + k := by unfold bCount2 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 2 * t1.val + 1, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 2 * t1.val + 1 := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub2StepBR isZRem2 isBPre2 at h1
      rw [isALadGe2_atB k _ t1.val p hp hlt_k, isALadGe2_atB k _ t1.val p hp hlt_k,
          isBLadLt2_atB k _ t1.val p hp hlt_k, isBLadLt2_atB k _ t1.val p hp hlt_k,
          hne1, hne4, hne5] at h1
      have hF : decide (t1.val < t1.val) = false := decide_eq_false (Nat.lt_irrefl _)
      have hT : decide (t1.val < t2.val) = true := decide_eq_true hlt
      rw [hF, hT] at h1; simp at h1
    · have hlt_k : 6 + 2 * t2.val + 1 < 6 + k := by unfold bCount2 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 2 * t2.val + 1, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 2 * t2.val + 1 := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub2StepBR isZRem2 isBPre2 at h1
      rw [isALadGe2_atB k _ t2.val p hp hlt_k, isALadGe2_atB k _ t2.val p hp hlt_k,
          isBLadLt2_atB k _ t2.val p hp hlt_k, isBLadLt2_atB k _ t2.val p hp hlt_k,
          hne1, hne4, hne5] at h1
      have hT : decide (t2.val < t1.val) = true := decide_eq_true hlt
      have hF : decide (t2.val < t2.val) = false := decide_eq_false (Nat.lt_irrefl _)
      rw [hT, hF] at h1; simp at h1
  have hStepBL_ne_BR : ∀ t1 t2 : Fin (bCount2 k), sub2StepBL k t1 ≠ sub2StepBR k t2 := by
    intro t1 t2 heq
    by_cases hteq : t1.val = t2.val
    · have hlt_k : 6 + 2 * t1.val + 1 < 6 + k := by unfold bCount2 at *; omega
      let p : Fin (6 + k + 1) := ⟨6 + 2 * t1.val + 1, by omega⟩
      have h1 := congrFun heq p; have hp : p.val = 6 + 2 * t1.val + 1 := rfl
      have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
      have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
      have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
      unfold sub2StepBL sub2StepBR isZRem2 isBPre2 at h1
      rw [isALadGe2_atB k _ t1.val p hp hlt_k, isALadGe2_atB k _ t1.val p hp hlt_k,
          isBLadLt2_atB k _ t1.val p hp hlt_k, isBLadLt2_atB k _ t1.val p hp hlt_k,
          hne1, hne4, hne5] at h1
      have hT : decide (t1.val < t1.val + 1) = true := decide_eq_true (by omega)
      have hF : decide (t1.val < t2.val) = false := decide_eq_false (by omega)
      rw [hT, hF] at h1; simp at h1
    · by_cases hlt : t1.val < t2.val
      · have hlt_k : 6 + 2 * (t1.val + 1) < 6 + k := by unfold bCount2 at *; omega
        let p : Fin (6 + k + 1) := ⟨6 + 2 * (t1.val + 1), by omega⟩
        have h1 := congrFun heq p; have hp : p.val = 6 + 2 * (t1.val + 1) := rfl
        have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
        have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
        have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
        unfold sub2StepBL sub2StepBR isZRem2 isBPre2 at h1
        rw [isALadGe2_atA k _ (t1.val + 1) p hp hlt_k, isALadGe2_atA k _ (t1.val + 1) p hp hlt_k,
            isBLadLt2_atA k _ (t1.val + 1) p hp hlt_k, isBLadLt2_atA k _ (t1.val + 1) p hp hlt_k,
            hne1, hne4, hne5] at h1
        have hT : decide (t1.val + 1 ≤ t1.val + 1) = true := decide_eq_true (Nat.le_refl _)
        have hF : decide (t2.val + 1 ≤ t1.val + 1) = false := decide_eq_false (by omega)
        rw [hT, hF] at h1; simp at h1
      · have hlt_k : 6 + 2 * (t2.val + 1) < 6 + k := by unfold bCount2 at *; omega
        let p : Fin (6 + k + 1) := ⟨6 + 2 * (t2.val + 1), by omega⟩
        have h1 := congrFun heq p; have hp : p.val = 6 + 2 * (t2.val + 1) := rfl
        have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
        have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
        have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
        unfold sub2StepBL sub2StepBR isZRem2 isBPre2 at h1
        rw [isALadGe2_atA k _ (t2.val + 1) p hp hlt_k, isALadGe2_atA k _ (t2.val + 1) p hp hlt_k,
            isBLadLt2_atA k _ (t2.val + 1) p hp hlt_k, isBLadLt2_atA k _ (t2.val + 1) p hp hlt_k,
            hne1, hne4, hne5] at h1
        have hF : decide (t1.val + 1 ≤ t2.val + 1) = false := decide_eq_false (by omega)
        have hT : decide (t2.val + 1 ≤ t2.val + 1) = true := decide_eq_true (Nat.le_refl _)
        rw [hF, hT] at h1; simp at h1
  have hBase1_ne_BL : ∀ t : Fin (bCount2 k), sub2BaseL k ⟨1, by decide⟩ ≠ sub2StepBL k t := by
    intro t heq
    have hlt_k : 6 + 2 * 0 < 6 + k := by have := t.isLt; unfold bCount2 at *; omega
    let p : Fin (6 + k + 1) := ⟨6 + 2 * 0, by omega⟩
    have h1 := congrFun heq p; have hp : p.val = 6 + 2 * 0 := rfl
    unfold sub2BaseL sub2StepBL isZRem2 isBPre2 at h1
    rw [isALadGe2_atA k _ 0 p hp hlt_k, isALadGe2_atA k _ 0 p hp hlt_k,
        isBLadLt2_atA k _ 0 p hp hlt_k] at h1
    have hT : decide (0 ≤ 0) = true := rfl
    have hF : decide (t.val + 1 ≤ 0) = false := decide_eq_false (by omega)
    rw [hT, hF] at h1; simp [p] at h1
  have hBase1_ne_BR : ∀ t : Fin (bCount2 k), sub2BaseL k ⟨1, by decide⟩ ≠ sub2StepBR k t := by
    intro t heq
    have hlt_k : 6 + 2 * 0 < 6 + k := by have := t.isLt; unfold bCount2 at *; omega
    let p : Fin (6 + k + 1) := ⟨6 + 2 * 0, by omega⟩
    have h1 := congrFun heq p; have hp : p.val = 6 + 2 * 0 := rfl
    unfold sub2BaseL sub2StepBR isZRem2 isBPre2 at h1
    rw [isALadGe2_atA k _ 0 p hp hlt_k, isALadGe2_atA k _ 0 p hp hlt_k,
        isBLadLt2_atA k _ 0 p hp hlt_k] at h1
    have hT : decide (0 ≤ 0) = true := rfl
    have hF : decide (t.val + 1 ≤ 0) = false := decide_eq_false (by omega)
    rw [hT, hF] at h1; simp [p] at h1
  have nodup_listOfFin : ∀ {α : Type} (n : Nat) (f : Fin n → α),
      (∀ i j : Fin n, f i = f j → i = j) → (listOfFin n f).Nodup := by
    intro α n f hinj
    induction n with
    | zero => exact List.nodup_nil
    | succ m ih =>
      simp only [listOfFin]
      rw [List.nodup_append]
      refine ⟨ih (fun i => f i.castSucc) (fun i j h => by
        have := hinj i.castSucc j.castSucc h; exact Fin.ext (by simpa using congrArg Fin.val this)),
        List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy; subst hy
      rcases (mem_listOfFin_iff _ _ _).mp hx with ⟨i, rfl⟩
      intro heq
      have := congrArg Fin.val (hinj i.castSucc (Fin.last m) heq)
      exact Nat.ne_of_lt i.isLt this
  have hmap_lof : ∀ {α β : Type} (n : Nat) (f : Fin n → α) (g : α → β),
      (listOfFin n f).map g = listOfFin n (fun i => g (f i)) := by
    intro α β n f g; induction n with
    | zero => rfl
    | succ m ih => simp [listOfFin, ih]
  let trL2 : Fin 10 → Nat := fun a => match a.val with
    | 0 => 49 | 1 => 50 | 2 => 52 | 3 => 56 | 4 => 12
    | 5 => 19 | 6 => 39 | 7 => 43 | 8 => 45 | _ => 46
  let trR2 : Fin 12 → Nat := fun b => match b.val with
    | 0 => 48 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 8 | 5 => 17
    | 6 => 18 | 7 => 35 | 8 => 44 | 9 => 47 | 10 => 55 | _ => 59
  have hBaseL_inj : ∀ i j : Fin 10, sub2BaseL k i = sub2BaseL k j → i = j := by
    intro i j heq
    have htr : trL2 i = trL2 j := by
      have := congrArg (baseTrace6 k) heq; rw [sub2BaseL_trace, sub2BaseL_trace] at this; exact this
    have hdec : ∀ a b : Fin 10, trL2 a = trL2 b → a = b := by decide
    exact hdec i j htr
  have hBaseR_inj : ∀ i j : Fin 12, sub2BaseR k i = sub2BaseR k j → i = j := by
    intro i j heq
    have htr : trR2 i = trR2 j := by
      have := congrArg (baseTrace6 k) heq; rw [sub2BaseR_trace, sub2BaseR_trace] at this; exact this
    have hdec : ∀ a b : Fin 12, trR2 a = trR2 b → a = b := by decide
    exact hdec i j htr
  have hBaseL_ne_BaseR : ∀ (i : Fin 10) (j : Fin 12), sub2BaseL k i ≠ sub2BaseR k j := by
    intro i j heq
    have htr : trL2 i = trR2 j := by
      have := congrArg (baseTrace6 k) heq; rw [sub2BaseL_trace, sub2BaseR_trace] at this; exact this
    have hdec : ∀ (a : Fin 10) (b : Fin 12), trL2 a ≠ trR2 b := by decide
    exact hdec i j htr
  have hBaseL_tr_ne_62 : ∀ i : Fin 10, baseTrace6 k (sub2BaseL k i) ≠ 62 := by
    intro i; rw [sub2BaseL_trace]; revert i; decide
  have hBaseR_tr_ne_62 : ∀ j : Fin 12, baseTrace6 k (sub2BaseR k j) ≠ 62 := by
    intro j; rw [sub2BaseR_trace]; revert j; decide
  have hBaseR_tr_ne_50 : ∀ j : Fin 12, baseTrace6 k (sub2BaseR k j) ≠ 50 := by
    intro j; rw [sub2BaseR_trace]; revert j; decide
  have hBaseL_eq_50_imp : ∀ i : Fin 10, baseTrace6 k (sub2BaseL k i) = 50 → i = ⟨1, by decide⟩ := by
    intro i h; rw [sub2BaseL_trace] at h; revert i h; decide
  refine ⟨?_, hlen⟩
  unfold termsL2 termsR2
  simp only [List.map_append, hmap_lof]
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨?_, nodup_listOfFin _ _ hStepBL_inj, ?_⟩
    · rw [List.nodup_append]
      refine ⟨nodup_listOfFin _ _ hBaseL_inj, nodup_listOfFin _ _ hStepAL_inj, ?_⟩
      intro x hx y hy heq; subst heq
      rcases (mem_listOfFin_iff _ _ _).mp hx with ⟨i, rfl⟩
      rcases (mem_listOfFin_iff _ _ _).mp hy with ⟨t, ht⟩
      exact hBaseL_tr_ne_62 i (by rw [← ht, sub2StepAL_trace])
    · intro x hx y hy heq; subst heq
      rcases (mem_listOfFin_iff _ _ _).mp hy with ⟨t, ht⟩
      simp only [List.mem_append, mem_listOfFin_iff] at hx
      rcases hx with ⟨i, rfl⟩ | ⟨tA, rfl⟩
      · have hi1 := hBaseL_eq_50_imp i (by rw [← ht, sub2StepBL_trace])
        subst hi1; exact hBase1_ne_BL t ht.symm
      · have htr := congrArg (baseTrace6 k) ht; rw [sub2StepBL_trace, sub2StepAL_trace] at htr; simp at htr
  · rw [List.nodup_append]
    refine ⟨?_, nodup_listOfFin _ _ hStepBR_inj, ?_⟩
    · rw [List.nodup_append]
      refine ⟨nodup_listOfFin _ _ hBaseR_inj, nodup_listOfFin _ _ hStepAR_inj, ?_⟩
      intro x hx y hy heq; subst heq
      rcases (mem_listOfFin_iff _ _ _).mp hx with ⟨j, rfl⟩
      rcases (mem_listOfFin_iff _ _ _).mp hy with ⟨t, ht⟩
      exact hBaseR_tr_ne_62 j (by rw [← ht, sub2StepAR_trace])
    · intro x hx y hy heq; subst heq
      rcases (mem_listOfFin_iff _ _ _).mp hy with ⟨t, ht⟩
      simp only [List.mem_append, mem_listOfFin_iff] at hx
      rcases hx with ⟨j, rfl⟩ | ⟨tA, rfl⟩
      · exact hBaseR_tr_ne_50 j (by rw [← ht, sub2StepBR_trace])
      · have htr := congrArg (baseTrace6 k) ht; rw [sub2StepBR_trace, sub2StepAR_trace] at htr; simp at htr
  · intro x hx y hy heq; subst heq
    simp only [List.mem_append, mem_listOfFin_iff] at hx hy
    rcases hx with (⟨i, rfl⟩ | ⟨tA, rfl⟩) | ⟨tB, rfl⟩
    · rcases hy with (⟨j, hj⟩ | ⟨tA, htA⟩) | ⟨tB, htB⟩
      · exact hBaseL_ne_BaseR i j hj.symm
      · exact hBaseL_tr_ne_62 i (by rw [← htA, sub2StepAR_trace])
      · have hi1 := hBaseL_eq_50_imp i (by rw [← htB, sub2StepBR_trace])
        subst hi1; exact hBase1_ne_BR tB htB.symm
    · rcases hy with (⟨j, hj⟩ | ⟨tA', htA'⟩) | ⟨tB, htB⟩
      · exact hBaseR_tr_ne_62 j (by rw [hj, sub2StepAL_trace])
      · exact hStepAL_ne_AR tA tA' htA'.symm
      · have htr := congrArg (baseTrace6 k) htB; rw [sub2StepBR_trace, sub2StepAL_trace] at htr; simp at htr
    · rcases hy with (⟨j, hj⟩ | ⟨tA, htA⟩) | ⟨tB', htB'⟩
      · exact hBaseR_tr_ne_50 j (by rw [hj, sub2StepBL_trace])
      · have htr := congrArg (baseTrace6 k) htA; rw [sub2StepAR_trace, sub2StepBL_trace] at htr; simp at htr
      · exact hStepBL_ne_BR tB tB' htB'.symm

end HECK24

end

end Papers.hec_ladder_facets
