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

public import Papers.hec_ladder_facets.Family2Ladder1

/-!
# Family2Ladder2

Part of the Lean 4 formalization of `other/hec-ladder-facets` (Hexagon `2612.05294v1`).
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

universe u

/-! ## 2. Exact All-`k` Transducer Validity over Any `OrderedWeightMonoid W` -/

/-- Auxiliary definition `state2` in `Family2Ladder2`. -/
def state2 (k t : Nat) (p : Fin (6 + k + 1)) : Fin 6 :=
  match (partyRole2 k p).val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨4, by decide⟩
  | 4 => ⟨0, by decide⟩
  | 5 => ⟨0, by decide⟩
  | 6 => if (p.val - 6) / 2 < t then ⟨1, by decide⟩ else ⟨0, by decide⟩
  | 7 => if (p.val - 6) / 2 < t then ⟨2, by decide⟩ else ⟨5, by decide⟩
  | _ => ⟨5, by decide⟩

/-- Auxiliary definition `initIn2` in `Family2Ladder2`. -/
def initIn2 (k : Nat) (p : Fin (6 + k + 1)) : Fin 16 :=
  match (partyRole2 k p).val with
  | 0 => ⟨8, by decide⟩
  | 1 => ⟨4, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨1, by decide⟩
  | 4 => ⟨15, by decide⟩
  | 5 => ⟨15, by decide⟩
  | 6 => ⟨15, by decide⟩
  | 7 => ⟨0, by decide⟩
  | _ => ⟨0, by decide⟩

/-- Auxiliary definition `anchorU2` in `Family2Ladder2`. -/
def anchorU2 (s : Fin 6) : Fin 4 :=
  match s.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨3, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨1, by decide⟩
  | 4 => ⟨1, by decide⟩
  | _ => ⟨3, by decide⟩

/-- Auxiliary definition `stepIn2` in `Family2Ladder2`. -/
def stepIn2 (k : Nat) (t : Fin (aCount2 k)) (p : Fin (6 + k + 1)) : Fin 4 :=
  match (partyRole2 k p).val with
  | 6 => if (p.val - 6) / 2 == t.val then ⟨3, by decide⟩ else anchorU2 (state2 k t.val p)
  | 7 => if (p.val - 6) / 2 == t.val then ⟨2, by decide⟩ else anchorU2 (state2 k t.val p)
  | _ => anchorU2 (state2 k t.val p)

/-- Auxiliary definition `capIn2` in `Family2Ladder2`. -/
def capIn2 (k : Nat) (p : Fin (6 + k + 1)) : Fin 64 :=
  match (partyRole2 k p).val with
  | 0 => ⟨30, by decide⟩
  | 1 => ⟨29, by decide⟩
  | 2 => ⟨43, by decide⟩
  | 3 => ⟨39, by decide⟩
  | 4 => ⟨16, by decide⟩
  | 5 => ⟨15, by decide⟩
  | 6 => ⟨30, by decide⟩
  | 7 => ⟨29, by decide⟩
  | _ => ⟨0, by decide⟩

/-- Auxiliary definition `subInitL2` in `Family2Ladder2`. -/
def subInitL2 (k : Nat) (i : Fin 4) (p : Fin (6 + k + 1)) : Bool :=
  bitAt 4 (initIn2 k p).val i

/-- Auxiliary definition `subInitR2` in `Family2Ladder2`. -/
def subInitR2 (k : Nat) (j : Fin 2) (p : Fin (6 + k + 1)) : Bool :=
  bitAt 2 (initK24 (initIn2 k p)).2.val j

/-- Auxiliary definition `subStepL2` in `Family2Ladder2`. -/
def subStepL2 (k : Nat) (t : Fin (aCount2 k)) (i : Fin 2) (p : Fin (6 + k + 1)) : Bool :=
  bitAt 2 (stepIn2 k t p).val i

/-- Auxiliary definition `subStepR2` in `Family2Ladder2`. -/
def subStepR2 (k : Nat) (t : Fin (aCount2 k)) (j : Fin 2) (p : Fin (6 + k + 1)) : Bool :=
  bitAt 2 (stepK24Of2 (state2 k t.val p) (stepIn2 k t p)).2.val j

/-- Auxiliary definition `subCapL2` in `Family2Ladder2`. -/
def subCapL2 (k : Nat) (i : Fin 6) (p : Fin (6 + k + 1)) : Bool :=
  bitAt 6 (capIn2 k p).val i

/-- Auxiliary definition `subCapR2` in `Family2Ladder2`. -/
def subCapR2 (k : Nat) (j : Fin 12) (p : Fin (6 + k + 1)) : Bool :=
  bitAt 12 (capG1 (state2 k (aCount2 k) p) (capIn2 k p)).val j

theorem encode_bitAt_id {n : Nat} (x : Fin (2 ^ n)) :
    encodeBits n (fun i => bitAt n x.val i) = x := by
  apply fin_eq_of_bitAt_eq; intro i; rw [bitAt_encodeBits]

theorem family2_transducer_bdy (k : Nat) (p : Fin (6 + k + 1)) :
    runHeteroTransducer (fun _ => Fin 6) (fun _ => 2) (fun _ => 2)
      initK24Vec (fun _ => stepK24Of2Vec) (fun _ => capG1Vec) (aCount2 k)
      { xInit := fun i => subInitL2 k i p
        xStep := fun t i => subStepL2 k t i p
        xCap  := fun i => subCapL2 k i p } =
      { yInit := fun j => subInitR2 k j p
        yStep := fun t j => subStepR2 k t j p
        yCap  := fun j => subCapR2 k j p } := by
  have hinit_st : (initK24 (initIn2 k p)).1 = state2 k 0 p := by
    unfold initIn2 state2
    generalize hr : partyRole2 k p = r
    rcases r with ⟨rv, hrv⟩
    match rv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 8 => rfl
    | 6 | 7 => simp [Nat.not_lt_zero]; rfl
    | m + 9 => omega
  have hstep_st : ∀ (t : Fin (aCount2 k)),
      (stepK24Of2 (state2 k t.val p) (stepIn2 k t p)).1 = state2 k (t.val + 1) p := by
    intro t
    unfold stepIn2 state2
    generalize hr : partyRole2 k p = r
    rcases r with ⟨rv, hrv⟩
    match rv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 8 => rfl
    | 6 =>
      by_cases hlt : (p.val - 6) / 2 < t.val
      · have hne : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne (by omega)
        have hlt1 : (p.val - 6) / 2 < t.val + 1 := by omega
        simp only [hlt, hne, hlt1, ↓reduceIte]; rfl
      · by_cases heq : (p.val - 6) / 2 = t.val
        · have hb : ((p.val - 6) / 2 == t.val) = true := beq_iff_eq.mpr heq
          have hlt1 : (p.val - 6) / 2 < t.val + 1 := by omega
          simp only [hlt, hb, hlt1, ↓reduceIte]; rfl
        · have hne : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne heq
          have hlt1 : ¬ ((p.val - 6) / 2 < t.val + 1) := by omega
          simp only [hlt, hne, hlt1, ↓reduceIte]; rfl
    | 7 =>
      by_cases hlt : (p.val - 6) / 2 < t.val
      · have hne : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne (by omega)
        have hlt1 : (p.val - 6) / 2 < t.val + 1 := by omega
        simp only [hlt, hne, hlt1, ↓reduceIte]; rfl
      · by_cases heq : (p.val - 6) / 2 = t.val
        · have hb : ((p.val - 6) / 2 == t.val) = true := beq_iff_eq.mpr heq
          have hlt1 : (p.val - 6) / 2 < t.val + 1 := by omega
          simp only [hlt, hb, hlt1, ↓reduceIte]; rfl
        · have hne : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne heq
          have hlt1 : ¬ ((p.val - 6) / 2 < t.val + 1) := by omega
          simp only [hlt, hne, hlt1, ↓reduceIte]; rfl
    | m + 9 => omega
  -- Induction on step count `m ≤ aCount2 k` for `runHeteroSteps`:
  have hsteps : ∀ (m : Nat) (hm : m ≤ aCount2 k),
      runHeteroSteps (fun _ => Fin 6) (fun _ => 2) (fun _ => 2) (fun _ => stepK24Of2Vec) m
        (state2 k 0 p) (fun t i => subStepL2 k ⟨t.val, by omega⟩ i p) =
      (state2 k m p, fun t j => subStepR2 k ⟨t.val, by omega⟩ j p) := by
    intro m; induction m with
    | zero =>
      intro _; simp only [runHeteroSteps]; congr 1; funext t; exact Fin.elim0 t
    | succ m ih =>
      intro hm
      simp only [runHeteroSteps, Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      dsimp only [stepK24Of2Vec]
      have henc : encodeBits 2 (fun i => subStepL2 k ⟨m, by omega⟩ i p) = stepIn2 k ⟨m, by omega⟩ p := by
        unfold subStepL2; exact @encode_bitAt_id 2 (stepIn2 k ⟨m, by omega⟩ p)
      rw [henc, hstep_st ⟨m, by omega⟩]
      congr 1; funext t j
      refine Fin.lastCases ?_ ?_ t
      · simp [subStepR2, decodeCut, Fin.val_last]
      · intro t0; simp
  unfold runHeteroTransducer
  dsimp only [initK24Vec, capG1Vec]
  have hencI : encodeBits 4 (fun i => subInitL2 k i p) = initIn2 k p := by
    unfold subInitL2; exact @encode_bitAt_id 4 (initIn2 k p)
  have hencC : encodeBits 6 (fun i => subCapL2 k i p) = capIn2 k p := by
    unfold subCapL2; exact @encode_bitAt_id 6 (capIn2 k p)
  rw [hencI, hinit_st, hsteps (aCount2 k) (Nat.le_refl _), hencC]
  rfl

theorem subInitL2_eq_base (k : Nat) :
    ∀ i : Fin 4, subInitL2 k i = sub2BaseL k ⟨i.val, by omega⟩ := by
  intro i; funext p
  by_cases h6 : p.val < 6
  · have hAL := isALadGe2_base k 0 p h6
    unfold subInitL2 initIn2 sub2BaseL isZRem2 partyRole2
    simp only [h6, hAL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with
    | 0 | 1 | 2 | 3 | 4 | 5 => rcases i with ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 | 3 => simp <;> rfl | m + 4 => omega
    | m + 6 => omega
  · have hne0 : (p.val == 0) = false := beq_false_of_ne (by omega)
    have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
    have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold subInitL2 initIn2 sub2BaseL isZRem2 isALadGe2 partyRole2
    by_cases hlt : p.val < 6 + k
    · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      by_cases hev : (p.val - 6) % 2 = 0
      · have hb : ((p.val - 6) % 2 == 0) = true := beq_iff_eq.mpr hev
        have h0 : 6 ≤ p.val := by omega
        simp only [hb, ↓reduceIte]
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 | 1 | 2 | 3 => simp [h0, hev]; rfl
        | m + 4 => omega
      · have hb : ((p.val - 6) % 2 == 0) = false := beq_false_of_ne hev
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 | 1 | 2 | 3 => simp [hev, hne0, hne1, hne2, hne3, hne4, hne5]; rfl
        | m + 4 => omega
    · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 | 1 | 2 | 3 => simp [hne0, hne1, hne2, hne3, hne4, hne5]; rfl
      | m + 4 => omega

theorem subInitR2_eq_base (k : Nat) :
    ∀ j : Fin 2, subInitR2 k j = sub2BaseR k ⟨0, by decide⟩ := by
  intro j; funext p
  by_cases h6 : p.val < 6
  · have hAL := isALadGe2_base k 0 p h6
    unfold subInitR2 initIn2 sub2BaseR isZRem2 partyRole2
    simp only [h6, hAL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with
    | 0 | 1 | 2 | 3 | 4 | 5 => rcases j with ⟨jv, hjv⟩; match jv with | 0 | 1 => simp <;> rfl | m + 2 => omega
    | m + 6 => omega
  · have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold subInitR2 initIn2 sub2BaseR isZRem2 isALadGe2 partyRole2
    by_cases hlt : p.val < 6 + k
    · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      by_cases hev : (p.val - 6) % 2 = 0
      · have hb : ((p.val - 6) % 2 == 0) = true := beq_iff_eq.mpr hev
        have h0 : 6 ≤ p.val := by omega
        simp only [hb, ↓reduceIte]
        rcases j with ⟨jv, hjv⟩
        match jv with | 0 | 1 => simp [h0, hev]; rfl | m + 2 => omega
      · have hb : ((p.val - 6) % 2 == 0) = false := beq_false_of_ne hev
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rcases j with ⟨jv, hjv⟩
        match jv with | 0 | 1 => simp [hev, hne4, hne5]; rfl | m + 2 => omega
    · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      rcases j with ⟨jv, hjv⟩
      match jv with | 0 | 1 => simp [hne4, hne5]; rfl | m + 2 => omega

theorem subCapL2_eq_base (k : Nat) :
    ∀ i : Fin 6, subCapL2 k i = sub2BaseL k ⟨i.val + 4, by omega⟩ := by
  intro i; funext p
  by_cases h6 : p.val < 6
  · have hAL := isALadGe2_base k 0 p h6
    have hBL := isBLadLt2_base k (bCount2 k) p h6
    unfold subCapL2 capIn2 sub2BaseL isA2 isB2 partyRole2
    simp only [h6, hAL, hBL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with
    | 0 | 1 | 2 | 3 | 4 | 5 => rcases i with ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> rfl | m + 6 => omega
    | m + 6 => omega
  · have hne0 : (p.val == 0) = false := beq_false_of_ne (by omega)
    have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
    have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold subCapL2 capIn2 sub2BaseL isA2 isB2 isALadGe2 isBLadLt2 partyRole2
    by_cases hlt : p.val < 6 + k
    · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      by_cases hev : (p.val - 6) % 2 = 0
      · have hb : ((p.val - 6) % 2 == 0) = true := beq_iff_eq.mpr hev
        have h0 : 6 ≤ p.val := by omega
        have hne1m : (p.val - 6) % 2 ≠ 1 := by omega
        simp only [hb, ↓reduceIte]
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 => simp [hne2, hne3]; rfl
        | 1 | 2 | 3 | 4 => simp [h0, hev]; rfl
        | 5 => simp [hne1m, hne1, hne2, hne3, hne5]; rfl
        | m + 6 => omega
      · have hb : ((p.val - 6) % 2 == 0) = false := beq_false_of_ne hev
        have h0 : 6 ≤ p.val := by omega
        have hodd : (p.val - 6) % 2 = 1 := by omega
        have hdiv : (p.val - 6) / 2 < bCount2 k := by unfold bCount2; omega
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 => simp [hne2, hne3]; rfl
        | 1 | 2 | 3 | 5 => simp [h0, hodd, hdiv]; rfl
        | 4 => simp [hev, hne0, hne2, hne3, hne5]; rfl
        | m + 6 => omega
    · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 | 1 | 2 | 3 | 4 | 5 => simp [hne0, hne1, hne2, hne3, hne4, hne5]; rfl
      | m + 6 => omega

theorem subCapR2_eq_base (k : Nat) :
    ∀ j : Fin 12, subCapR2 k j = sub2BaseR k (if h : j.val < 8 then ⟨j.val + 1, by omega⟩ else ⟨j.val, j.isLt⟩) := by
  intro j; funext p
  have hstFinal : state2 k (aCount2 k) p =
      match (partyRole2 k p).val with
      | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩
      | 3 => ⟨4, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨0, by decide⟩
      | 6 => ⟨1, by decide⟩ | 7 => ⟨2, by decide⟩ | _ => ⟨5, by decide⟩ := by
    unfold state2 partyRole2
    by_cases h6 : p.val < 6
    · simp only [h6, ↓reduceDIte]
      rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢; match pv with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | m + 6 => omega
    · by_cases hlt : p.val < 6 + k
      · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
        by_cases hev : (p.val - 6) % 2 = 0
        · have hb : ((p.val - 6) % 2 == 0) = true := beq_iff_eq.mpr hev
          have ha : (p.val - 6) / 2 < aCount2 k := by unfold aCount2; omega
          simp [hb, ha]
        · have hb : ((p.val - 6) % 2 == 0) = false := beq_false_of_ne hev
          have ha : (p.val - 6) / 2 < aCount2 k := by unfold aCount2; omega
          simp [hb, ha]
      · simp [h6, hlt]
  unfold subCapR2; rw [hstFinal]
  by_cases h6 : p.val < 6
  · have hAL := isALadGe2_base k 0 p h6
    have hBL := isBLadLt2_base k (bCount2 k) p h6
    unfold capIn2 sub2BaseR isA2 isB2 partyRole2
    simp only [h6, hAL, hBL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with
    | 0 | 1 | 2 | 3 | 4 | 5 => rcases j with ⟨jv, hjv⟩; match jv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => simp <;> rfl | m + 12 => omega
    | m + 6 => omega
  · have hne0 : (p.val == 0) = false := beq_false_of_ne (by omega)
    have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
    have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold capIn2 sub2BaseR isA2 isB2 isALadGe2 isBLadLt2 partyRole2
    by_cases hlt : p.val < 6 + k
    · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      by_cases hev : (p.val - 6) % 2 = 0
      · have hb : ((p.val - 6) % 2 == 0) = true := beq_iff_eq.mpr hev
        have h0 : 6 ≤ p.val := by omega
        have hne1m : (p.val - 6) % 2 ≠ 1 := by omega
        simp only [hb, ↓reduceIte]
        rcases j with ⟨jv, hjv⟩
        match jv with
        | 0 | 4 | 6 | 9 | 10 | 11 => simp [h0, hev]; rfl
        | 1 | 2 | 3 | 5 | 7 | 8 => simp [hne1m, hne0, hne1, hne2, hne3, hne4, hne5]; rfl
        | m + 12 => omega
      · have hb : ((p.val - 6) % 2 == 0) = false := beq_false_of_ne hev
        have h0 : 6 ≤ p.val := by omega
        have hodd : (p.val - 6) % 2 = 1 := by omega
        have hdiv : (p.val - 6) / 2 < bCount2 k := by unfold bCount2; omega
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rcases j with ⟨jv, hjv⟩
        match jv with
        | 1 | 5 | 6 | 9 | 10 | 11 => simp [h0, hodd, hdiv]; rfl
        | 0 | 2 | 3 | 4 | 7 | 8 => simp [hev, hne0, hne1, hne2, hne3, hne4, hne5]; rfl
        | m + 12 => omega
    · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      rcases j with ⟨jv, hjv⟩
      match jv with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
          simp [hne0, hne1, hne2, hne3, hne4, hne5]; rfl
      | m + 12 => omega

theorem subStepL2_0_eq (k : Nat) :
    ∀ t : Fin (aCount2 k), subStepL2 k t ⟨0, by decide⟩ = fun p => !(sub2StepAL k t p) := by
  intro t; funext p
  by_cases h6 : p.val < 6
  · have hAL := isALadGe2_base k (t.val + 1) p h6
    have hBL := isBLadLt2_base k t.val p h6
    unfold subStepL2 stepIn2 state2 sub2StepAL isZRem2 isBPre2 partyRole2
    simp only [h6, hAL, hBL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> rfl | m + 6 => omega
  · have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
    have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold subStepL2 stepIn2 state2 sub2StepAL isZRem2 isBPre2 isALadGe2 isBLadLt2 partyRole2
    by_cases hlt : p.val < 6 + k
    · have h0 : 6 ≤ p.val := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      by_cases hev : (p.val - 6) % 2 = 0
      · have hb : ((p.val - 6) % 2 == 0) = true := beq_iff_eq.mpr hev
        have hne1m : (p.val - 6) % 2 ≠ 1 := by omega
        simp only [hb, ↓reduceIte]
        by_cases hdiv : (p.val - 6) / 2 < t.val
        · have hneq : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne (by omega)
          have hnge : ¬ (t.val + 1 ≤ (p.val - 6) / 2) := by omega
          simp [hdiv, hneq, hnge, hne1m, hne1, hne2, hne3, hne4, hne5]; rfl
        · by_cases heqt : (p.val - 6) / 2 = t.val
          · have hbeq : ((p.val - 6) / 2 == t.val) = true := beq_iff_eq.mpr heqt
            have hnge : ¬ (t.val + 1 ≤ (p.val - 6) / 2) := by omega
            simp [hdiv, hbeq, hnge, hne1m, hne1, hne2, hne3, hne4, hne5]; rfl
          · have hneq : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne heqt
            have hge : t.val + 1 ≤ (p.val - 6) / 2 := by omega
            simp [hdiv, hneq, hge, h0, hev]; rfl
      · have hb : ((p.val - 6) % 2 == 0) = false := beq_false_of_ne hev
        have hodd : (p.val - 6) % 2 = 1 := by omega
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        by_cases hdiv : (p.val - 6) / 2 < t.val
        · have hneq : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne (by omega)
          simp [hdiv, hneq, h0, hodd]; rfl
        · by_cases heqt : (p.val - 6) / 2 = t.val
          · have hbeq : ((p.val - 6) / 2 == t.val) = true := beq_iff_eq.mpr heqt
            simp [hdiv, hbeq, hev, hne1, hne2, hne3, hne4, hne5]; rfl
          · have hneq : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne heqt
            simp [hdiv, hneq, hev, hne1, hne2, hne3, hne4, hne5]; rfl
    · simp [h6, hlt, hne1, hne2, hne3, hne4, hne5]; rfl

theorem subStepR2_1_eq (k : Nat) :
    ∀ t : Fin (aCount2 k), subStepR2 k t ⟨1, by decide⟩ = fun p => !(sub2StepAR k t p) := by
  intro t; funext p
  by_cases h6 : p.val < 6
  · have hAL := isALadGe2_base k t.val p h6
    have hBL := isBLadLt2_base k t.val p h6
    unfold subStepR2 stepIn2 state2 sub2StepAR isZRem2 isBPre2 partyRole2
    simp only [h6, hAL, hBL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> rfl | m + 6 => omega
  · have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
    have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold subStepR2 stepIn2 state2 sub2StepAR isZRem2 isBPre2 isALadGe2 isBLadLt2 partyRole2
    by_cases hlt : p.val < 6 + k
    · have h0 : 6 ≤ p.val := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      by_cases hev : (p.val - 6) % 2 = 0
      · have hb : ((p.val - 6) % 2 == 0) = true := beq_iff_eq.mpr hev
        have hne1m : (p.val - 6) % 2 ≠ 1 := by omega
        simp only [hb, ↓reduceIte]
        by_cases hdiv : (p.val - 6) / 2 < t.val
        · have hneq : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne (by omega)
          have hnge : ¬ (t.val ≤ (p.val - 6) / 2) := by omega
          simp [hdiv, hneq, hnge, hne1m, hne1, hne2, hne3, hne4, hne5]; rfl
        · by_cases heqt : (p.val - 6) / 2 = t.val
          · have hbeq : ((p.val - 6) / 2 == t.val) = true := beq_iff_eq.mpr heqt
            have hge : t.val ≤ (p.val - 6) / 2 := by omega
            simp [hdiv, hbeq, hge, h0, hev]; rfl
          · have hneq : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne heqt
            have hge : t.val ≤ (p.val - 6) / 2 := by omega
            simp [hdiv, hneq, hge, h0, hev]; rfl
      · have hb : ((p.val - 6) % 2 == 0) = false := beq_false_of_ne hev
        have hodd : (p.val - 6) % 2 = 1 := by omega
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        by_cases hdiv : (p.val - 6) / 2 < t.val
        · have hneq : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne (by omega)
          simp [hdiv, hneq, h0, hodd]; rfl
        · by_cases heqt : (p.val - 6) / 2 = t.val
          · have hbeq : ((p.val - 6) / 2 == t.val) = true := beq_iff_eq.mpr heqt
            simp [hdiv, hbeq, hev, hne1, hne2, hne3, hne4, hne5]; rfl
          · have hneq : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne heqt
            simp [hdiv, hneq, hev, hne1, hne2, hne3, hne4, hne5]; rfl
    · simp [h6, hlt, hne1, hne2, hne3, hne4, hne5]; rfl

theorem subStepL2_1_eq (k : Nat) :
    ∀ t : Fin (aCount2 k),
      subStepL2 k t ⟨1, by decide⟩ = fun p => !(isZRem2 k (t.val + 1) p || isBPre2 k (t.val + 1) p) := by
  intro t; funext p
  by_cases h6 : p.val < 6
  · have hAL := isALadGe2_base k (t.val + 1) p h6
    have hBL := isBLadLt2_base k (t.val + 1) p h6
    unfold subStepL2 stepIn2 state2 isZRem2 isBPre2 partyRole2
    simp only [h6, hAL, hBL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> rfl | m + 6 => omega
  · have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold subStepL2 stepIn2 state2 isZRem2 isBPre2 isALadGe2 isBLadLt2 partyRole2
    by_cases hlt : p.val < 6 + k
    · have h0 : 6 ≤ p.val := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      by_cases hev : (p.val - 6) % 2 = 0
      · have hb : ((p.val - 6) % 2 == 0) = true := beq_iff_eq.mpr hev
        have hne1m : (p.val - 6) % 2 ≠ 1 := by omega
        simp only [hb, ↓reduceIte]
        by_cases hdiv : (p.val - 6) / 2 < t.val
        · have hneq : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne (by omega)
          have hnge : ¬ (t.val + 1 ≤ (p.val - 6) / 2) := by omega
          simp [hdiv, hneq, hnge, hne1m, hne1, hne4, hne5]; rfl
        · by_cases heqt : (p.val - 6) / 2 = t.val
          · have hbeq : ((p.val - 6) / 2 == t.val) = true := beq_iff_eq.mpr heqt
            have hnge : ¬ (t.val + 1 ≤ (p.val - 6) / 2) := by omega
            simp [hbeq, hnge, hne1m, hne1, hne4, hne5]; rfl
          · have hneq : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne heqt
            have hge : t.val + 1 ≤ (p.val - 6) / 2 := by omega
            simp [hdiv, hneq, hge, h0, hev]; rfl
      · have hb : ((p.val - 6) % 2 == 0) = false := beq_false_of_ne hev
        have hodd : (p.val - 6) % 2 = 1 := by omega
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        by_cases hdiv : (p.val - 6) / 2 < t.val
        · have hneq : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne (by omega)
          have hlt1 : (p.val - 6) / 2 < t.val + 1 := by omega
          simp [hdiv, hneq, hlt1, h0, hodd]; rfl
        · by_cases heqt : (p.val - 6) / 2 = t.val
          · have hbeq : ((p.val - 6) / 2 == t.val) = true := beq_iff_eq.mpr heqt
            have hlt1 : (p.val - 6) / 2 < t.val + 1 := by omega
            simp [hbeq, hlt1, h0, hodd]; rfl
          · have hneq : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne heqt
            have hnl1 : ¬ ((p.val - 6) / 2 < t.val + 1) := by omega
            simp [hdiv, hneq, hnl1, hev, hne1, hne4, hne5]; rfl
    · simp [h6, hlt, hne1, hne4, hne5]; rfl

theorem subStepR2_0_eq (k : Nat) :
    ∀ t : Fin (aCount2 k),
      subStepR2 k t ⟨0, by decide⟩ = fun p => !(isZRem2 k (t.val + 1) p || isBPre2 k t.val p) := by
  intro t; funext p
  by_cases h6 : p.val < 6
  · have hAL := isALadGe2_base k (t.val + 1) p h6
    have hBL := isBLadLt2_base k t.val p h6
    unfold subStepR2 stepIn2 state2 isZRem2 isBPre2 partyRole2
    simp only [h6, hAL, hBL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> rfl | m + 6 => omega
  · have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold subStepR2 stepIn2 state2 isZRem2 isBPre2 isALadGe2 isBLadLt2 partyRole2
    by_cases hlt : p.val < 6 + k
    · have h0 : 6 ≤ p.val := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      by_cases hev : (p.val - 6) % 2 = 0
      · have hb : ((p.val - 6) % 2 == 0) = true := beq_iff_eq.mpr hev
        have hne1m : (p.val - 6) % 2 ≠ 1 := by omega
        simp only [hb, ↓reduceIte]
        by_cases hdiv : (p.val - 6) / 2 < t.val
        · have hneq : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne (by omega)
          have hnge : ¬ (t.val + 1 ≤ (p.val - 6) / 2) := by omega
          simp [hdiv, hneq, hnge, hne1m, hne1, hne4, hne5]; rfl
        · by_cases heqt : (p.val - 6) / 2 = t.val
          · have hbeq : ((p.val - 6) / 2 == t.val) = true := beq_iff_eq.mpr heqt
            have hnge : ¬ (t.val + 1 ≤ (p.val - 6) / 2) := by omega
            simp [hdiv, hbeq, hnge, hne1m, hne1, hne4, hne5]; rfl
          · have hneq : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne heqt
            have hge : t.val + 1 ≤ (p.val - 6) / 2 := by omega
            simp [hdiv, hneq, hge, h0, hev]; rfl
      · have hb : ((p.val - 6) % 2 == 0) = false := beq_false_of_ne hev
        have hodd : (p.val - 6) % 2 = 1 := by omega
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        by_cases hdiv : (p.val - 6) / 2 < t.val
        · have hneq : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne (by omega)
          simp [hdiv, hneq, h0, hodd]; rfl
        · by_cases heqt : (p.val - 6) / 2 = t.val
          · have hbeq : ((p.val - 6) / 2 == t.val) = true := beq_iff_eq.mpr heqt
            simp [hdiv, hbeq, hev, hne1, hne4, hne5]; rfl
          · have hneq : ((p.val - 6) / 2 == t.val) = false := beq_false_of_ne heqt
            simp [hdiv, hneq, hev, hne1, hne4, hne5]; rfl
    · simp [h6, hlt, hne1, hne4, hne5]; rfl

/-- Exact polymorphic holographic validity of `k24_2ladder_G1` over ANY `OrderedWeightMonoid W`
    (covering `RatWeight`, `Nat`, `Int`, and any non-negative ordered weight monoid) for ALL `k : Nat`. -/
theorem family2_valid_W {W : Type u} [OrderedWeightMonoid W]
    (k : Nat) {V : Nat}
    (edges : List (Fin V × Fin V × W))
    (hw : ∀ e ∈ edges, (0 : W) ≤ e.2.2)
    (bdyRegion : Fin V → Option (Fin (6 + k + 1))) :
    closedFormRHS2 k (minCutEntropy edges bdyRegion) ≤
      closedFormLHS2 k (minCutEntropy edges bdyRegion) := by
  let S := minCutEntropy edges bdyRegion
  have htr := hetero_transducer_minCutEntropy_inequality
    (fun _ => Fin 6) (fun _ => phiK24Pseudometric) (fun _ => 2) (fun _ => 2)
    (fun _ => 1) (fun _ _ => 1) capG1Alpha
    initK24Vec (fun _ => stepK24Of2Vec) (fun _ => capG1Vec) (aCount2 k)
    initK24Vec_valid (fun _ _ => stepK24_2Vec_valid) capG1Vec_valid
    (subInitL2 k) (subStepL2 k) (subCapL2 k)
    (subInitR2 k) (subStepR2 k) (subCapR2 k)
    (family2_transducer_bdy k) edges hw bdyRegion
  have hInitL := subInitL2_eq_base k
  have hInitR := subInitR2_eq_base k
  have hCapL := subCapL2_eq_base k
  have hCapR_idx := subCapR2_eq_base k
  have hStepL0 := subStepL2_0_eq k
  have hStepR1 := subStepR2_1_eq k
  have hStepL1 := subStepL2_1_eq k
  have hStepR0 := subStepR2_0_eq k
  -- Evaluate raw LHS and RHS sums in `OrderedWeightMonoid W`!
  have hS_compl : ∀ X : Fin (6 + k + 1) → Bool, S (fun p => !(X p)) = S X :=
    fun X => minCutEntropy_compl_eq edges bdyRegion X
  have hL_init_cap :
      sumFinW 4 (fun i => nsmulW 1 (S (subInitL2 k i))) +
      sumFinW 6 (fun i => nsmulW (capG1Alpha i) (S (subCapL2 k i))) =
      evalWeightedTerms S (listOfFin 10 (fun i => (w2BaseL i, sub2BaseL k i))) := by
    let b (n : Nat) (hn : n < 10) : W := S (sub2BaseL k ⟨n, hn⟩)
    have h1 : sumFinW 4 (fun i => nsmulW 1 (S (subInitL2 k i))) +
        sumFinW 6 (fun i => nsmulW (capG1Alpha i) (S (subCapL2 k i))) =
        ((((0 + (0 + b 0 (by decide))) + (0 + b 1 (by decide))) + (0 + b 2 (by decide))) + (0 + b 3 (by decide))) +
        ((((((0 + (0 + b 4 (by decide))) + ((0 + b 5 (by decide)) + b 5 (by decide))) +
          (0 + b 6 (by decide))) + (0 + b 7 (by decide))) + (0 + b 8 (by decide))) + (0 + b 9 (by decide))) := by
      simp only [sumFinW, hInitL, hCapL]; rfl
    have h2 : evalWeightedTerms S (listOfFin 10 (fun i => (w2BaseL i, sub2BaseL k i))) =
        ((((((((((0 + (0 + b 0 (by decide))) + (0 + b 1 (by decide))) + (0 + b 2 (by decide))) +
          (0 + b 3 (by decide))) + (0 + b 4 (by decide))) + ((0 + b 5 (by decide)) + b 5 (by decide))) +
          (0 + b 6 (by decide))) + (0 + b 7 (by decide))) + (0 + b 8 (by decide))) + (0 + b 9 (by decide))) := by
      rw [evalWeightedTerms_listOfFin]; rfl
    rw [h1, h2]; simp only [owm_zero_add, owm_add_assoc]
  have hR_init_cap :
      sumFinW 2 (fun j => S (subInitR2 k j)) +
      sumFinW 12 (fun j => S (subCapR2 k j)) =
      evalWeightedTerms S (listOfFin 12 (fun j => (w2BaseR j, sub2BaseR k j))) := by
    let r (n : Nat) (hn : n < 12) : W := S (sub2BaseR k ⟨n, hn⟩)
    have h1 : sumFinW 2 (fun j => S (subInitR2 k j)) + sumFinW 12 (fun j => S (subCapR2 k j)) =
        ((0 + r 0 (by decide)) + r 0 (by decide)) +
        ((((((((((((0 + r 1 (by decide)) + r 2 (by decide)) + r 3 (by decide)) + r 4 (by decide)) +
          r 5 (by decide)) + r 6 (by decide)) + r 7 (by decide)) + r 8 (by decide)) +
          r 8 (by decide)) + r 9 (by decide)) + r 10 (by decide)) + r 11 (by decide)) := by
      simp only [sumFinW, hInitR, hCapR_idx]; rfl
    have h2 : evalWeightedTerms S (listOfFin 12 (fun j => (w2BaseR j, sub2BaseR k j))) =
        ((((((((((((0 + ((0 + r 0 (by decide)) + r 0 (by decide))) + (0 + r 1 (by decide))) +
          (0 + r 2 (by decide))) + (0 + r 3 (by decide))) + (0 + r 4 (by decide))) +
          (0 + r 5 (by decide))) + (0 + r 6 (by decide))) + (0 + r 7 (by decide))) +
          ((0 + r 8 (by decide)) + r 8 (by decide))) + (0 + r 9 (by decide))) +
          (0 + r 10 (by decide))) + (0 + r 11 (by decide))) := by
      rw [evalWeightedTerms_listOfFin]; rfl
    rw [h1, h2]; simp only [owm_zero_add, owm_add_assoc]
  have hStepL_split :
      sumFinW (aCount2 k) (fun t => sumFinW 2 (fun i => nsmulW 1 (S (subStepL2 k t i)))) =
      sumFinW (aCount2 k) (fun t => S (sub2StepAL k t)) +
      sumFinW (aCount2 k) (fun t => S (fun p => isZRem2 k (t.val + 1) p || isBPre2 k (t.val + 1) p)) := by
    rw [← sumFinW_add]
    apply sumFinW_congr; intro t
    simp only [sumFinW, nsmulW_one, owm_zero_add]
    change S (subStepL2 k t ⟨0, by decide⟩) + S (subStepL2 k t ⟨1, by decide⟩) = _
    rw [hStepL0 t, hStepL1 t, hS_compl, hS_compl]
  have hStepR_split :
      sumFinW (aCount2 k) (fun t => sumFinW 2 (fun j => S (subStepR2 k t j))) =
      sumFinW (aCount2 k) (fun t => S (fun p => isZRem2 k (t.val + 1) p || isBPre2 k t.val p)) +
      sumFinW (aCount2 k) (fun t => S (sub2StepAR k t)) := by
    rw [← sumFinW_add]
    apply sumFinW_congr; intro t
    simp only [sumFinW, owm_zero_add]
    change S (subStepR2 k t ⟨0, by decide⟩) + S (subStepR2 k t ⟨1, by decide⟩) = _
    rw [hStepR0 t, hStepR1 t, hS_compl, hS_compl]
  have hreg : ∀ (a b c d : W), (a + (b + c)) + d = (a + d) + b + c := by
    intro a b c d
    rw [← owm_add_assoc a b c, owm_add_assoc (a + b) c d, owm_add_comm c d,
        ← owm_add_assoc (a + b) d c, owm_add_assoc a b d, owm_add_comm b d,
        ← owm_add_assoc a d b]
  have hreg2 : ∀ (a b c d : W), (a + (b + c)) + d = (a + d) + c + b := by
    intro a b c d
    rw [hreg a b c d, owm_add_assoc (a + d) b c, owm_add_comm b c, ← owm_add_assoc (a + d) c b]
  change ((sumFinW 2 (fun j => S (subInitR2 k j)) +
      sumFinW (aCount2 k) (fun t => sumFinW 2 (fun j => S (subStepR2 k t j)))) +
      sumFinW 12 (fun j => S (subCapR2 k j))) ≤
    ((sumFinW 4 (fun i => nsmulW 1 (S (subInitL2 k i))) +
      sumFinW (aCount2 k) (fun t => sumFinW 2 (fun i => nsmulW 1 (S (subStepL2 k t i))))) +
      sumFinW 6 (fun i => nsmulW (capG1Alpha i) (S (subCapL2 k i)))) at htr
  rw [hStepR_split, hStepL_split, hreg2, hreg, hR_init_cap, hL_init_cap] at htr
  -- Now compare `aCount2 k` vs `bCount2 k`: either `k` is even (`a = b`) or `k` is odd (`a = b + 1`, last B-wire cancels)!
  have hev_or : aCount2 k = bCount2 k ∨ aCount2 k = bCount2 k + 1 := by
    unfold aCount2 bCount2; omega
  change evalWeightedTerms S (termsR2 k) ≤ evalWeightedTerms S (termsL2 k)
  unfold termsR2 termsL2
  rw [evalWeightedTerms_append, evalWeightedTerms_append, evalWeightedTerms_append, evalWeightedTerms_append]
  have hStepEval : ∀ (m : Nat) (f : Fin m → Fin (6 + k + 1) → Bool),
      evalWeightedTerms S (listOfFin m (fun t => (1, f t))) = sumFinW m (fun t => S (f t)) := by
    intro m f; rw [evalWeightedTerms_listOfFin]; exact sumFinW_congr m _ _ (fun t => nsmulW_one (S (f t)))
  rw [hStepEval, hStepEval, hStepEval, hStepEval]
  have hcast : ∀ {m n : Nat} (h : m = n) (g : Nat → W),
      sumFinW m (fun t => g t.val) = sumFinW n (fun t => g t.val) := by
    intro m n h g; subst h; rfl
  rcases hev_or with hab | hab
  · -- Even `k`: `aCount2 k = bCount2 k`, direct equality!
    have hBL : sumFinW (aCount2 k) (fun t => S (fun p => isZRem2 k (t.val + 1) p || isBPre2 k (t.val + 1) p)) =
        sumFinW (bCount2 k) (fun t => S (sub2StepBL k t)) := hcast hab (fun t => S (fun p => isZRem2 k (t + 1) p || isBPre2 k (t + 1) p))
    have hBR : sumFinW (aCount2 k) (fun t => S (fun p => isZRem2 k (t.val + 1) p || isBPre2 k t.val p)) =
        sumFinW (bCount2 k) (fun t => S (sub2StepBR k t)) := hcast hab (fun t => S (fun p => isZRem2 k (t + 1) p || isBPre2 k t p))
    rw [hBL, hBR] at htr; exact htr
  · -- Odd `k`: `aCount2 k = bCount2 k + 1`, the final `(t = bCount2 k)` B-wire is identical on LHS and RHS!
    have hlast_eq : (fun p : Fin (6 + k + 1) => isZRem2 k (bCount2 k + 1) p || isBPre2 k (bCount2 k + 1) p) =
        (fun p : Fin (6 + k + 1) => isZRem2 k (bCount2 k + 1) p || isBPre2 k (bCount2 k) p) := by
      funext p
      unfold isBPre2 isBLadLt2
      have hno : ¬ (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 = bCount2 k) := by
        unfold aCount2 bCount2 at *; omega
      by_cases h1 : (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 < bCount2 k)
      · have h2 : (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 < bCount2 k + 1) := by omega
        simp [h1, h2]
      · have h2 : ¬ (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 2 = 1 ∧ (p.val - 6) / 2 < bCount2 k + 1) := by omega
        simp [h1, h2]
    have hBL : sumFinW (aCount2 k) (fun t => S (fun p => isZRem2 k (t.val + 1) p || isBPre2 k (t.val + 1) p)) =
        sumFinW (bCount2 k) (fun t => S (sub2StepBL k t)) +
        S (fun p => isZRem2 k (bCount2 k + 1) p || isBPre2 k (bCount2 k + 1) p) := by
      rw [hcast hab (fun t => S (fun p => isZRem2 k (t + 1) p || isBPre2 k (t + 1) p))]; rfl
    have hBR : sumFinW (aCount2 k) (fun t => S (fun p => isZRem2 k (t.val + 1) p || isBPre2 k t.val p)) =
        sumFinW (bCount2 k) (fun t => S (sub2StepBR k t)) +
        S (fun p => isZRem2 k (bCount2 k + 1) p || isBPre2 k (bCount2 k) p) := by
      rw [hcast hab (fun t => S (fun p => isZRem2 k (t + 1) p || isBPre2 k t p))]; rfl
    rw [hBL, hBR, hlast_eq] at htr
    rw [← owm_add_assoc, ← owm_add_assoc] at htr
    exact OrderedWeightMonoid.le_of_add_le_add_right htr

theorem family2_valid_rat (k : Nat) {V : Nat}
    (edges : List (Fin V × Fin V × RatWeight))
    (hw : ∀ e ∈ edges, (0 : RatWeight) ≤ e.2.2)
    (bdyRegion : Fin V → Option (Fin (6 + k + 1))) :
    closedFormRHS2 k (minCutEntropy edges bdyRegion) ≤
      closedFormLHS2 k (minCutEntropy edges bdyRegion) :=
  family2_valid_W k edges hw bdyRegion

theorem family2_valid_nat (k : Nat) {V : Nat}
    (edges : List (Fin V × Fin V × Nat))
    (bdyRegion : Fin V → Option (Fin (6 + k + 1))) :
    closedFormRHS2 k (minCutEntropy edges bdyRegion) ≤
      closedFormLHS2 k (minCutEntropy edges bdyRegion) :=
  family2_valid_W k edges (fun _ _ => Nat.zero_le _) bdyRegion

theorem family2_valid_star_int (k : Nat) (w : Fin (6 + k + 1) → Nat) :
    0 ≤ evalPhys (physNetCoeff2 k) (fun X => Int.ofNat (starEntropy w X)) := by
  rw [evalPhys_physNetCoeff2]
  unfold closedFormLHS2 closedFormRHS2
  rw [evalWeightedTerms_ofNat, evalWeightedTerms_ofNat]
  have hnat := family2_valid_nat k (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))
  have hcongrL : evalWeightedTerms (starEntropy w) (termsL2 k) =
      evalWeightedTerms (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) (termsL2 k) :=
    evalWeightedTerms_congr _ _ _ (fun e _ => (minCutEntropy_starFlowerEdges_eq w e.2).symm)
  have hcongrR : evalWeightedTerms (starEntropy w) (termsR2 k) =
      evalWeightedTerms (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (6 + k + 1))) (termsR2 k) :=
    evalWeightedTerms_congr _ _ _ (fun e _ => (minCutEntropy_starFlowerEdges_eq w e.2).symm)
  rw [hcongrL, hcongrR]
  exact Int.sub_nonneg_of_le (Int.ofNat_le.mpr hnat)

end HECK24

end

end Papers.hec_ladder_facets
