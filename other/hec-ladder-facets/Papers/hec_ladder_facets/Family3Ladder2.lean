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

public import Papers.hec_ladder_facets.Family3Ladder1

/-!
# Family3Ladder2

Part of the Lean 4 formalization of `other/hec-ladder-facets` (Hexagon `2612.05294v1`).
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

universe u

/-! ## 2. Exact All-`k` Transducer Validity over Any `OrderedWeightMonoid W` -/

/-- Auxiliary definition `state3` in `Family3Ladder2`. -/
def state3 (k t : Nat) (p : Fin (6 + k + 1)) : Fin 6 :=
  match (partyRole3 k p).val with
  | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩
  | 3 => ⟨4, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨0, by decide⟩
  | 6 => if (p.val - 6) / 3 < t then ⟨1, by decide⟩ else ⟨0, by decide⟩
  | 7 => if (p.val - 6) / 3 < t then ⟨2, by decide⟩ else ⟨5, by decide⟩
  | 8 => if (p.val - 6) / 3 < t then ⟨3, by decide⟩ else ⟨0, by decide⟩
  | _ => ⟨5, by decide⟩

/-- Auxiliary definition `initIn3` in `Family3Ladder2`. -/
def initIn3 (k : Nat) (p : Fin (6 + k + 1)) : Fin 16 :=
  match (partyRole3 k p).val with
  | 0 => ⟨8, by decide⟩ | 1 => ⟨4, by decide⟩ | 2 => ⟨2, by decide⟩
  | 3 => ⟨1, by decide⟩ | 4 => ⟨15, by decide⟩ | 5 => ⟨15, by decide⟩
  | 6 => ⟨15, by decide⟩ | 7 => ⟨0, by decide⟩ | 8 => ⟨15, by decide⟩
  | _ => ⟨0, by decide⟩

/-- Auxiliary definition `anchorU3` in `Family3Ladder2`. -/
def anchorU3 (s : Fin 6) : Fin 8 :=
  match s.val with
  | 0 => ⟨0, by decide⟩ | 1 => ⟨5, by decide⟩ | 2 => ⟨0, by decide⟩
  | 3 => ⟨6, by decide⟩ | 4 => ⟨4, by decide⟩ | _ => ⟨7, by decide⟩

/-- Auxiliary definition `stepIn3` in `Family3Ladder2`. -/
def stepIn3 (k : Nat) (t : Fin (nA3 k)) (p : Fin (6 + k + 1)) : Fin 8 :=
  match (partyRole3 k p).val with
  | 6 => if (p.val - 6) / 3 == t.val then ⟨5, by decide⟩ else anchorU3 (state3 k t.val p)
  | 7 => if (p.val - 6) / 3 == t.val then ⟨3, by decide⟩ else anchorU3 (state3 k t.val p)
  | 8 => if (p.val - 6) / 3 == t.val then ⟨6, by decide⟩ else anchorU3 (state3 k t.val p)
  | _ => anchorU3 (state3 k t.val p)

/-- Auxiliary definition `capIn3` in `Family3Ladder2`. -/
def capIn3 (k : Nat) (p : Fin (6 + k + 1)) : Fin 64 :=
  match (partyRole3 k p).val with
  | 0 => ⟨30, by decide⟩ | 1 => ⟨29, by decide⟩ | 2 => ⟨43, by decide⟩
  | 3 => ⟨39, by decide⟩ | 4 => ⟨16, by decide⟩ | 5 => ⟨15, by decide⟩
  | 6 => ⟨30, by decide⟩ | 7 => ⟨29, by decide⟩ | 8 => ⟨43, by decide⟩
  | _ => ⟨0, by decide⟩

/-- Auxiliary definition `subInitL3` in `Family3Ladder2`. -/
def subInitL3 (k : Nat) (i : Fin 4) (p : Fin (6 + k + 1)) : Bool := bitAt 4 (initIn3 k p).val i
/-- Auxiliary definition `subInitR3` in `Family3Ladder2`. -/
def subInitR3 (k : Nat) (j : Fin 2) (p : Fin (6 + k + 1)) : Bool := bitAt 2 (initK24 (initIn3 k p)).2.val j
/-- Auxiliary definition `subStepL3` in `Family3Ladder2`. -/
def subStepL3 (k : Nat) (t : Fin (nA3 k)) (i : Fin 3) (p : Fin (6 + k + 1)) : Bool := bitAt 3 (stepIn3 k t p).val i
/-- Auxiliary definition `subStepR3` in `Family3Ladder2`. -/
def subStepR3 (k : Nat) (t : Fin (nA3 k)) (j : Fin 3) (p : Fin (6 + k + 1)) : Bool := bitAt 3 (stepK24Of3 (state3 k t.val p) (stepIn3 k t p)).2.val j
/-- Auxiliary definition `subCapL3` in `Family3Ladder2`. -/
def subCapL3 (k : Nat) (i : Fin 6) (p : Fin (6 + k + 1)) : Bool := bitAt 6 (capIn3 k p).val i
/-- Auxiliary definition `subCapR3` in `Family3Ladder2`. -/
def subCapR3 (k : Nat) (j : Fin 12) (p : Fin (6 + k + 1)) : Bool := bitAt 12 (capG1 (state3 k (nA3 k) p) (capIn3 k p)).val j

theorem encode_bitAt_id3 {n : Nat} (x : Fin (2 ^ n)) :
    encodeBits n (fun i => bitAt n x.val i) = x := by
  apply fin_eq_of_bitAt_eq; intro i; rw [bitAt_encodeBits]

theorem family3_transducer_bdy (k : Nat) (p : Fin (6 + k + 1)) :
    runHeteroTransducer (fun _ => Fin 6) (fun _ => 3) (fun _ => 3)
      initK24Vec (fun _ => stepK24Of3Vec) (fun _ => capG1Vec) (nA3 k)
      { xInit := fun i => subInitL3 k i p
        xStep := fun t i => subStepL3 k t i p
        xCap  := fun i => subCapL3 k i p } =
      { yInit := fun j => subInitR3 k j p
        yStep := fun t j => subStepR3 k t j p
        yCap  := fun j => subCapR3 k j p } := by
  have hinit_st : (initK24 (initIn3 k p)).1 = state3 k 0 p := by
    unfold initIn3 state3
    generalize hr : partyRole3 k p = r
    rcases r with ⟨rv, hrv⟩
    match rv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 9 => rfl
    | 6 | 7 | 8 => simp [Nat.not_lt_zero]; rfl
    | m + 10 => omega
  have hstep_st : ∀ (t : Fin (nA3 k)),
      (stepK24Of3 (state3 k t.val p) (stepIn3 k t p)).1 = state3 k (t.val + 1) p := by
    intro t; unfold stepIn3 state3
    generalize hr : partyRole3 k p = r
    rcases r with ⟨rv, hrv⟩
    match rv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 9 => rfl
    | 6 =>
      by_cases hlt : (p.val - 6) / 3 < t.val
      · have hne : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
        have hlt1 : (p.val - 6) / 3 < t.val + 1 := by omega
        simp only [hlt, hne, hlt1, ↓reduceIte]; rfl
      · by_cases heq : (p.val - 6) / 3 = t.val
        · have hb : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
          have hlt1 : (p.val - 6) / 3 < t.val + 1 := by omega
          simp only [hlt, hb, hlt1, ↓reduceIte]; rfl
        · have hne : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
          have hlt1 : ¬ ((p.val - 6) / 3 < t.val + 1) := by omega
          simp only [hlt, hne, hlt1, ↓reduceIte]; rfl
    | 7 =>
      by_cases hlt : (p.val - 6) / 3 < t.val
      · have hne : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
        have hlt1 : (p.val - 6) / 3 < t.val + 1 := by omega
        simp only [hlt, hne, hlt1, ↓reduceIte]; rfl
      · by_cases heq : (p.val - 6) / 3 = t.val
        · have hb : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
          have hlt1 : (p.val - 6) / 3 < t.val + 1 := by omega
          simp only [hlt, hb, hlt1, ↓reduceIte]; rfl
        · have hne : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
          have hlt1 : ¬ ((p.val - 6) / 3 < t.val + 1) := by omega
          simp only [hlt, hne, hlt1, ↓reduceIte]; rfl
    | 8 =>
      by_cases hlt : (p.val - 6) / 3 < t.val
      · have hne : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
        have hlt1 : (p.val - 6) / 3 < t.val + 1 := by omega
        simp only [hlt, hne, hlt1, ↓reduceIte]; rfl
      · by_cases heq : (p.val - 6) / 3 = t.val
        · have hb : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
          have hlt1 : (p.val - 6) / 3 < t.val + 1 := by omega
          simp only [hlt, hb, hlt1, ↓reduceIte]; rfl
        · have hne : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
          have hlt1 : ¬ ((p.val - 6) / 3 < t.val + 1) := by omega
          simp only [hlt, hne, hlt1, ↓reduceIte]; rfl
    | m + 10 => omega
  have hsteps : ∀ (m : Nat) (hm : m ≤ nA3 k),
      runHeteroSteps (fun _ => Fin 6) (fun _ => 3) (fun _ => 3) (fun _ => stepK24Of3Vec) m
        (state3 k 0 p) (fun t i => subStepL3 k ⟨t.val, by omega⟩ i p) =
      (state3 k m p, fun t j => subStepR3 k ⟨t.val, by omega⟩ j p) := by
    intro m; induction m with
    | zero => intro _; simp only [runHeteroSteps]; congr 1; funext t; exact Fin.elim0 t
    | succ m ih =>
      intro hm; simp only [runHeteroSteps, Fin.val_castSucc, Fin.val_last]; rw [ih (by omega)]
      dsimp only [stepK24Of3Vec]
      have henc : encodeBits 3 (fun i => subStepL3 k ⟨m, by omega⟩ i p) = stepIn3 k ⟨m, by omega⟩ p := by
        unfold subStepL3; exact @encode_bitAt_id3 3 (stepIn3 k ⟨m, by omega⟩ p)
      rw [henc, hstep_st ⟨m, by omega⟩]
      congr 1; funext t j; refine Fin.lastCases (by simp [subStepR3, decodeCut, Fin.val_last]) (fun _ => by simp) t
  unfold runHeteroTransducer; dsimp only [initK24Vec, capG1Vec]
  have hencI : encodeBits 4 (fun i => subInitL3 k i p) = initIn3 k p := by
    unfold subInitL3; exact @encode_bitAt_id3 4 (initIn3 k p)
  have hencC : encodeBits 6 (fun i => subCapL3 k i p) = capIn3 k p := by
    unfold subCapL3; exact @encode_bitAt_id3 6 (capIn3 k p)
  rw [hencI, hinit_st, hsteps (nA3 k) (Nat.le_refl _), hencC]
  rfl

theorem subInitL3_eq_base (k : Nat) :
    ∀ i : Fin 4, subInitL3 k i = sub3BaseL k ⟨i.val, by omega⟩ := by
  intro i; funext p
  by_cases h6 : p.val < 6
  · have hAL := isALadGe3_base k 0 p h6
    have hCL := isCLadGe3_base k 0 p h6
    unfold subInitL3 initIn3 sub3BaseL isZRem3 partyRole3
    simp only [h6, hAL, hCL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with | 0 | 1 | 2 | 3 | 4 | 5 => (rcases i with ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 | 3 => simp <;> rfl | m + 4 => omega) | m + 6 => omega
  · have hne0 : (p.val == 0) = false := beq_false_of_ne (by omega)
    have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
    have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold subInitL3 initIn3 sub3BaseL isZRem3 isALadGe3 isCLadGe3 partyRole3
    by_cases hlt : p.val < 6 + k
    · have h0 : 6 ≤ p.val := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      have hmod3 : (p.val - 6) % 3 = 0 ∨ (p.val - 6) % 3 = 1 ∨ (p.val - 6) % 3 = 2 := by omega
      rcases hmod3 with hmod | hmod | hmod
      · have hb0 : ((p.val - 6) % 3 == 0) = true := beq_iff_eq.mpr hmod
        simp only [hb0, ↓reduceIte]; rcases i with ⟨iv, hiv⟩
        match iv with | 0 | 1 | 2 | 3 => simp [h0, hmod]; rfl | m + 4 => omega
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = true := beq_iff_eq.mpr hmod
        have hne0m : (p.val - 6) % 3 ≠ 0 := by omega
        have hne2m : (p.val - 6) % 3 ≠ 2 := by omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]; rcases i with ⟨iv, hiv⟩
        match iv with | 0 | 1 | 2 | 3 => simp [hne0m, hne2m, hne0, hne1, hne2, hne3, hne4, hne5]; rfl | m + 4 => omega
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = false := beq_false_of_ne (by omega)
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]; rcases i with ⟨iv, hiv⟩
        match iv with | 0 | 1 | 2 | 3 => simp [h0, hmod]; rfl | m + 4 => omega
    · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]; rcases i with ⟨iv, hiv⟩
      match iv with | 0 | 1 | 2 | 3 => simp [hne0, hne1, hne2, hne3, hne4, hne5]; rfl | m + 4 => omega

theorem subInitR3_eq_base (k : Nat) :
    ∀ j : Fin 2, subInitR3 k j = sub3BaseR k ⟨0, by decide⟩ := by
  intro j; funext p
  by_cases h6 : p.val < 6
  · have hAL := isALadGe3_base k 0 p h6
    have hCL := isCLadGe3_base k 0 p h6
    unfold subInitR3 initIn3 sub3BaseR isZRem3 partyRole3
    simp only [h6, hAL, hCL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with | 0 | 1 | 2 | 3 | 4 | 5 => (rcases j with ⟨jv, hjv⟩; match jv with | 0 | 1 => simp <;> rfl | m + 2 => omega) | m + 6 => omega
  · have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold subInitR3 initIn3 sub3BaseR isZRem3 isALadGe3 isCLadGe3 partyRole3
    by_cases hlt : p.val < 6 + k
    · have h0 : 6 ≤ p.val := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      have hmod3 : (p.val - 6) % 3 = 0 ∨ (p.val - 6) % 3 = 1 ∨ (p.val - 6) % 3 = 2 := by omega
      rcases hmod3 with hmod | hmod | hmod
      · have hb0 : ((p.val - 6) % 3 == 0) = true := beq_iff_eq.mpr hmod
        simp only [hb0, ↓reduceIte]; rcases j with ⟨jv, hjv⟩
        match jv with | 0 | 1 => simp [h0, hmod]; rfl | m + 2 => omega
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = true := beq_iff_eq.mpr hmod
        have hne0m : (p.val - 6) % 3 ≠ 0 := by omega
        have hne2m : (p.val - 6) % 3 ≠ 2 := by omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]; rcases j with ⟨jv, hjv⟩
        match jv with | 0 | 1 => simp [hne0m, hne2m, hne4, hne5]; rfl | m + 2 => omega
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = false := beq_false_of_ne (by omega)
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]; rcases j with ⟨jv, hjv⟩
        match jv with | 0 | 1 => simp [h0, hmod]; rfl | m + 2 => omega
    · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]; rcases j with ⟨jv, hjv⟩
      match jv with | 0 | 1 => simp [hne4, hne5]; rfl | m + 2 => omega

theorem subCapL3_eq_base (k : Nat) :
    ∀ i : Fin 6, subCapL3 k i = sub3BaseL k ⟨i.val + 4, by omega⟩ := by
  intro i; funext p
  by_cases h6 : p.val < 6
  · have hAL := isALadGe3_base k 0 p h6
    have hBL := isBLadLt3_base k (nB3 k) p h6
    have hCL := isCLadGe3_base k 0 p h6
    unfold subCapL3 capIn3 sub3BaseL isA3 isB3 isC3 partyRole3
    simp only [h6, hAL, hBL, hCL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with | 0 | 1 | 2 | 3 | 4 | 5 => (rcases i with ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> rfl | m + 6 => omega) | m + 6 => omega
  · have hne0 : (p.val == 0) = false := beq_false_of_ne (by omega)
    have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
    have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold subCapL3 capIn3 sub3BaseL isA3 isB3 isC3 isALadGe3 isBLadLt3 isCLadGe3 partyRole3
    by_cases hlt : p.val < 6 + k
    · have h0 : 6 ≤ p.val := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      have hmod3 : (p.val - 6) % 3 = 0 ∨ (p.val - 6) % 3 = 1 ∨ (p.val - 6) % 3 = 2 := by omega
      rcases hmod3 with hmod | hmod | hmod
      · have hb0 : ((p.val - 6) % 3 == 0) = true := beq_iff_eq.mpr hmod
        have hne1m : (p.val - 6) % 3 ≠ 1 := by omega
        have hne2m : (p.val - 6) % 3 ≠ 2 := by omega
        simp only [hb0, ↓reduceIte]; rcases i with ⟨iv, hiv⟩
        match iv with
        | 1 | 2 | 3 | 4 => simp [h0, hmod]; rfl
        | 0 | 5 => simp [hne1m, hne2m, hne1, hne2, hne3, hne5]; rfl
        | m + 6 => omega
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = true := beq_iff_eq.mpr hmod
        have hne0m : (p.val - 6) % 3 ≠ 0 := by omega
        have hne2m : (p.val - 6) % 3 ≠ 2 := by omega
        have hdiv : (p.val - 6) / 3 < nB3 k := by unfold nB3; omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]; rcases i with ⟨iv, hiv⟩
        match iv with
        | 1 | 2 | 3 | 5 => simp [h0, hmod, hdiv]; rfl
        | 0 | 4 => simp [hne0m, hne2m, hne0, hne2, hne3, hne5]; rfl
        | m + 6 => omega
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = false := beq_false_of_ne (by omega)
        have hne0m : (p.val - 6) % 3 ≠ 0 := by omega
        have hne1m : (p.val - 6) % 3 ≠ 1 := by omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]; rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 | 2 | 4 | 5 => simp [h0, hmod]; rfl
        | 1 | 3 => simp [hne0m, hne1m, hne0, hne1, hne3, hne4, hne5]; rfl
        | m + 6 => omega
    · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]; rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 | 1 | 2 | 3 | 4 | 5 => simp [hne0, hne1, hne2, hne3, hne4, hne5]; rfl
      | m + 6 => omega

theorem subCapR3_eq_base (k : Nat) :
    ∀ j : Fin 12, subCapR3 k j = sub3BaseR k (if h : j.val < 8 then ⟨j.val + 1, by omega⟩ else ⟨j.val, j.isLt⟩) := by
  intro j; funext p
  have hstFinal : state3 k (nA3 k) p =
      match (partyRole3 k p).val with
      | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩
      | 3 => ⟨4, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨0, by decide⟩
      | 6 => ⟨1, by decide⟩ | 7 => ⟨2, by decide⟩ | 8 => ⟨3, by decide⟩ | _ => ⟨5, by decide⟩ := by
    unfold state3 partyRole3
    by_cases h6 : p.val < 6
    · simp only [h6, ↓reduceDIte]; rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
      match pv with | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> rfl | m + 6 => omega
    · by_cases hlt : p.val < 6 + k
      · have ha : (p.val - 6) / 3 < nA3 k := by unfold nA3; omega
        simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
        have hmod3 : (p.val - 6) % 3 = 0 ∨ (p.val - 6) % 3 = 1 ∨ (p.val - 6) % 3 = 2 := by omega
        rcases hmod3 with hmod | hmod | hmod
        · simp [hmod, ha]
        · simp [hmod, ha]
        · simp [hmod, ha]
      · simp [h6, hlt]
  unfold subCapR3; rw [hstFinal]
  by_cases h6 : p.val < 6
  · have hAL := isALadGe3_base k 0 p h6
    have hBL := isBLadLt3_base k (nB3 k) p h6
    have hCL := isCLadGe3_base k 0 p h6
    unfold capIn3 sub3BaseR isA3 isB3 isC3 partyRole3
    simp only [h6, hAL, hBL, hCL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with | 0 | 1 | 2 | 3 | 4 | 5 => (rcases j with ⟨jv, hjv⟩; match jv with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => simp <;> rfl | m + 12 => omega) | m + 6 => omega
  · have hne0 : (p.val == 0) = false := beq_false_of_ne (by omega)
    have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
    have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold capIn3 sub3BaseR isA3 isB3 isC3 isALadGe3 isBLadLt3 isCLadGe3 partyRole3
    by_cases hlt : p.val < 6 + k
    · have h0 : 6 ≤ p.val := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      have hmod3 : (p.val - 6) % 3 = 0 ∨ (p.val - 6) % 3 = 1 ∨ (p.val - 6) % 3 = 2 := by omega
      rcases hmod3 with hmod | hmod | hmod
      · have hb0 : ((p.val - 6) % 3 == 0) = true := beq_iff_eq.mpr hmod
        have hne1m : (p.val - 6) % 3 ≠ 1 := by omega
        have hne2m : (p.val - 6) % 3 ≠ 2 := by omega
        simp only [hb0, ↓reduceIte]; rcases j with ⟨jv, hjv⟩
        match jv with
        | 0 | 4 | 6 | 9 | 10 | 11 => simp [h0, hmod]; rfl
        | 1 | 2 | 3 | 5 | 7 | 8 => simp [hne1m, hne2m, hne0, hne1, hne2, hne3, hne4, hne5]; rfl
        | m + 12 => omega
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = true := beq_iff_eq.mpr hmod
        have hne0m : (p.val - 6) % 3 ≠ 0 := by omega
        have hne2m : (p.val - 6) % 3 ≠ 2 := by omega
        have hdiv : (p.val - 6) / 3 < nB3 k := by unfold nB3; omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]; rcases j with ⟨jv, hjv⟩
        match jv with
        | 1 | 5 | 6 | 9 | 10 | 11 => simp [h0, hmod, hdiv]; rfl
        | 0 | 2 | 3 | 4 | 7 | 8 => simp [hne0m, hne2m, hne0, hne1, hne2, hne3, hne4, hne5]; rfl
        | m + 12 => omega
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = false := beq_false_of_ne (by omega)
        have hne0m : (p.val - 6) % 3 ≠ 0 := by omega
        have hne1m : (p.val - 6) % 3 ≠ 1 := by omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]; rcases j with ⟨jv, hjv⟩
        match jv with
        | 2 | 7 | 8 | 9 | 10 => simp [h0, hmod]; rfl
        | 0 | 1 | 3 | 4 | 5 | 6 | 11 => simp [hne0m, hne1m, hne0, hne1, hne2, hne3, hne4, hne5]; rfl
        | m + 12 => omega
    · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]; rcases j with ⟨jv, hjv⟩
      match jv with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
          simp [hne0, hne1, hne2, hne3, hne4, hne5]; rfl
      | m + 12 => omega

theorem subStepL3_0_eq (k : Nat) :
    ∀ t : Fin (nA3 k), subStepL3 k t ⟨0, by decide⟩ = fun p => !(isZRem3 k (t.val + 1) p || isBPre3 k (t.val + 1) p) := by
  intro t; funext p
  by_cases h6 : p.val < 6
  · have hAL := isALadGe3_base k (t.val + 1) p h6
    have hBL := isBLadLt3_base k (t.val + 1) p h6
    have hCL := isCLadGe3_base k (t.val + 1) p h6
    unfold subStepL3 stepIn3 state3 isZRem3 isBPre3 partyRole3
    simp only [h6, hAL, hBL, hCL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> rfl | m + 6 => omega
  · have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold subStepL3 stepIn3 state3 isZRem3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3 partyRole3
    by_cases hlt : p.val < 6 + k
    · have h0 : 6 ≤ p.val := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      have hmod3 : (p.val - 6) % 3 = 0 ∨ (p.val - 6) % 3 = 1 ∨ (p.val - 6) % 3 = 2 := by omega
      rcases hmod3 with hmod | hmod | hmod
      · have hb0 : ((p.val - 6) % 3 == 0) = true := beq_iff_eq.mpr hmod
        have hne1m : (p.val - 6) % 3 ≠ 1 := by omega
        have hne2m : (p.val - 6) % 3 ≠ 2 := by omega
        simp only [hb0, ↓reduceIte]
        by_cases hd : (p.val - 6) / 3 < t.val
        · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
          have hnge : ¬ (t.val + 1 ≤ (p.val - 6) / 3) := by omega
          simp [hd, hneq, hnge, hne1m, hne2m, hne1, hne4, hne5]; rfl
        · by_cases heq : (p.val - 6) / 3 = t.val
          · have hbeq : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
            have hnge : ¬ (t.val + 1 ≤ (p.val - 6) / 3) := by omega
            simp [hbeq, hnge, hne1m, hne2m, hne1, hne4, hne5]; rfl
          · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
            have hge : t.val + 1 ≤ (p.val - 6) / 3 := by omega
            simp [hd, hneq, hge, h0, hmod]; rfl
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = true := beq_iff_eq.mpr hmod
        have hne0m : (p.val - 6) % 3 ≠ 0 := by omega
        have hne2m : (p.val - 6) % 3 ≠ 2 := by omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : (p.val - 6) / 3 < t.val
        · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
          have hlt1 : (p.val - 6) / 3 < t.val + 1 := by omega
          simp [hd, hneq, hlt1, h0, hmod]; rfl
        · by_cases heq : (p.val - 6) / 3 = t.val
          · have hbeq : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
            have hlt1 : (p.val - 6) / 3 < t.val + 1 := by omega
            simp [hbeq, hlt1, h0, hmod]; rfl
          · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
            have hnl1 : ¬ ((p.val - 6) / 3 < t.val + 1) := by omega
            simp [hd, hneq, hnl1, hne0m, hne2m, hne1, hne4, hne5]; rfl
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = false := beq_false_of_ne (by omega)
        have hne0m : (p.val - 6) % 3 ≠ 0 := by omega
        have hne1m : (p.val - 6) % 3 ≠ 1 := by omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : (p.val - 6) / 3 < t.val
        · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
          have hnge : ¬ (t.val + 1 ≤ (p.val - 6) / 3) := by omega
          simp [hd, hneq, hnge, hne0m, hne1m, hne1, hne4, hne5]; rfl
        · by_cases heq : (p.val - 6) / 3 = t.val
          · have hbeq : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
            have hnge : ¬ (t.val + 1 ≤ (p.val - 6) / 3) := by omega
            simp [hbeq, hnge, hne0m, hne1m, hne1, hne4, hne5]; rfl
          · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
            have hge : t.val + 1 ≤ (p.val - 6) / 3 := by omega
            simp [hd, hneq, hge, h0, hmod]; rfl
    · simp [h6, hlt, hne1, hne4, hne5]; rfl

theorem subStepR3_0_eq (k : Nat) :
    ∀ t : Fin (nA3 k), subStepR3 k t ⟨0, by decide⟩ = fun p => !(isZRem3 k (t.val + 1) p || isBPre3 k t.val p) := by
  intro t; funext p
  by_cases h6 : p.val < 6
  · have hAL := isALadGe3_base k (t.val + 1) p h6
    have hBL := isBLadLt3_base k t.val p h6
    have hCL := isCLadGe3_base k (t.val + 1) p h6
    unfold subStepR3 stepIn3 state3 isZRem3 isBPre3 partyRole3
    simp only [h6, hAL, hBL, hCL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> rfl | m + 6 => omega
  · have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold subStepR3 stepIn3 state3 isZRem3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3 partyRole3
    by_cases hlt : p.val < 6 + k
    · have h0 : 6 ≤ p.val := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      have hmod3 : (p.val - 6) % 3 = 0 ∨ (p.val - 6) % 3 = 1 ∨ (p.val - 6) % 3 = 2 := by omega
      rcases hmod3 with hmod | hmod | hmod
      · have hb0 : ((p.val - 6) % 3 == 0) = true := beq_iff_eq.mpr hmod
        have hne1m : (p.val - 6) % 3 ≠ 1 := by omega
        have hne2m : (p.val - 6) % 3 ≠ 2 := by omega
        simp only [hb0, ↓reduceIte]
        by_cases hd : (p.val - 6) / 3 < t.val
        · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
          have hnge : ¬ (t.val + 1 ≤ (p.val - 6) / 3) := by omega
          simp [hd, hneq, hnge, hne1m, hne2m, hne1, hne4, hne5]; rfl
        · by_cases heq : (p.val - 6) / 3 = t.val
          · have hbeq : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
            have hnge : ¬ (t.val + 1 ≤ (p.val - 6) / 3) := by omega
            simp [hd, hbeq, hnge, hne1m, hne2m, hne1, hne4, hne5]; rfl
          · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
            have hge : t.val + 1 ≤ (p.val - 6) / 3 := by omega
            simp [hd, hneq, hge, h0, hmod]; rfl
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = true := beq_iff_eq.mpr hmod
        have hne0m : (p.val - 6) % 3 ≠ 0 := by omega
        have hne2m : (p.val - 6) % 3 ≠ 2 := by omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : (p.val - 6) / 3 < t.val
        · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
          simp [hd, hneq, h0, hmod]; rfl
        · by_cases heq : (p.val - 6) / 3 = t.val
          · have hbeq : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
            simp [hd, hbeq, hne0m, hne2m, hne1, hne4, hne5]; rfl
          · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
            simp [hd, hneq, hne0m, hne2m, hne1, hne4, hne5]; rfl
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = false := beq_false_of_ne (by omega)
        have hne0m : (p.val - 6) % 3 ≠ 0 := by omega
        have hne1m : (p.val - 6) % 3 ≠ 1 := by omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : (p.val - 6) / 3 < t.val
        · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
          have hnge : ¬ (t.val + 1 ≤ (p.val - 6) / 3) := by omega
          simp [hd, hneq, hnge, hne0m, hne1m, hne1, hne4, hne5]; rfl
        · by_cases heq : (p.val - 6) / 3 = t.val
          · have hbeq : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
            have hnge : ¬ (t.val + 1 ≤ (p.val - 6) / 3) := by omega
            simp [hd, hbeq, hnge, hne0m, hne1m, hne1, hne4, hne5]; rfl
          · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
            have hge : t.val + 1 ≤ (p.val - 6) / 3 := by omega
            simp [hd, hneq, hge, h0, hmod]; rfl
    · simp [h6, hlt, hne1, hne4, hne5]; rfl

theorem subStepL3_1_eq (k : Nat) :
    ∀ t : Fin (nA3 k), subStepL3 k t ⟨1, by decide⟩ =
      fun p => !((p.val == 4) || (p.val == 5) || isA3 k p || isBPre3 k t.val p || isCLadGe3 k (t.val + 1) p || (p.val == 3)) := by
  intro t; funext p
  by_cases h6 : p.val < 6
  · have hAL := isALadGe3_base k 0 p h6
    have hBL := isBLadLt3_base k t.val p h6
    have hCL := isCLadGe3_base k (t.val + 1) p h6
    unfold subStepL3 stepIn3 state3 isA3 isBPre3 partyRole3
    simp only [h6, hAL, hBL, hCL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> rfl | m + 6 => omega
  · have hne0 : (p.val == 0) = false := beq_false_of_ne (by omega)
    have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold subStepL3 stepIn3 state3 isA3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3 partyRole3
    by_cases hlt : p.val < 6 + k
    · have h0 : 6 ≤ p.val := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      have hmod3 : (p.val - 6) % 3 = 0 ∨ (p.val - 6) % 3 = 1 ∨ (p.val - 6) % 3 = 2 := by omega
      rcases hmod3 with hmod | hmod | hmod
      · have hb0 : ((p.val - 6) % 3 == 0) = true := beq_iff_eq.mpr hmod
        simp only [hb0, ↓reduceIte]
        by_cases hd : (p.val - 6) / 3 < t.val
        · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
          simp [hd, hneq, h0, hmod]; rfl
        · by_cases heq : (p.val - 6) / 3 = t.val
          · have hbeq : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
            simp [hd, hbeq, h0, hmod]; rfl
          · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
            simp [hd, hneq, h0, hmod]; rfl
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = true := beq_iff_eq.mpr hmod
        have hne0m : (p.val - 6) % 3 ≠ 0 := by omega
        have hne2m : (p.val - 6) % 3 ≠ 2 := by omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : (p.val - 6) / 3 < t.val
        · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
          simp [hd, hneq, h0, hmod]; rfl
        · by_cases heq : (p.val - 6) / 3 = t.val
          · have hbeq : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
            simp [hd, hbeq, hne0m, hne2m, hne0, hne1, hne3, hne4, hne5]; rfl
          · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
            simp [hd, hneq, hne0m, hne2m, hne0, hne1, hne3, hne4, hne5]; rfl
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = false := beq_false_of_ne (by omega)
        have hne0m : (p.val - 6) % 3 ≠ 0 := by omega
        have hne1m : (p.val - 6) % 3 ≠ 1 := by omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : (p.val - 6) / 3 < t.val
        · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
          have hnge : ¬ (t.val + 1 ≤ (p.val - 6) / 3) := by omega
          simp [hd, hneq, hnge, hne0m, hne1m, hne0, hne1, hne3, hne4, hne5]; rfl
        · by_cases heq : (p.val - 6) / 3 = t.val
          · have hbeq : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
            have hnge : ¬ (t.val + 1 ≤ (p.val - 6) / 3) := by omega
            simp [hd, hbeq, hnge, hne0m, hne1m, hne0, hne1, hne3, hne4, hne5]; rfl
          · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
            have hge : t.val + 1 ≤ (p.val - 6) / 3 := by omega
            simp [hd, hneq, hge, h0, hmod]; rfl
    · simp [h6, hlt, hne0, hne1, hne3, hne4, hne5]; rfl

theorem subStepR3_1_eq (k : Nat) :
    ∀ t : Fin (nA3 k), subStepR3 k t ⟨1, by decide⟩ =
      fun p => !((p.val == 4) || (p.val == 5) || isA3 k p || isBPre3 k t.val p || isCLadGe3 k t.val p || (p.val == 3)) := by
  intro t; funext p
  by_cases h6 : p.val < 6
  · have hAL := isALadGe3_base k 0 p h6
    have hBL := isBLadLt3_base k t.val p h6
    have hCL := isCLadGe3_base k t.val p h6
    unfold subStepR3 stepIn3 state3 isA3 isBPre3 partyRole3
    simp only [h6, hAL, hBL, hCL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> rfl | m + 6 => omega
  · have hne0 : (p.val == 0) = false := beq_false_of_ne (by omega)
    have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold subStepR3 stepIn3 state3 isA3 isBPre3 isALadGe3 isBLadLt3 isCLadGe3 partyRole3
    by_cases hlt : p.val < 6 + k
    · have h0 : 6 ≤ p.val := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      have hmod3 : (p.val - 6) % 3 = 0 ∨ (p.val - 6) % 3 = 1 ∨ (p.val - 6) % 3 = 2 := by omega
      rcases hmod3 with hmod | hmod | hmod
      · have hb0 : ((p.val - 6) % 3 == 0) = true := beq_iff_eq.mpr hmod
        simp only [hb0, ↓reduceIte]
        by_cases hd : (p.val - 6) / 3 < t.val
        · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
          simp [hd, hneq, h0, hmod]; rfl
        · by_cases heq : (p.val - 6) / 3 = t.val
          · have hbeq : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
            simp [hd, hbeq, h0, hmod]; rfl
          · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
            simp [hd, hneq, h0, hmod]; rfl
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = true := beq_iff_eq.mpr hmod
        have hne0m : (p.val - 6) % 3 ≠ 0 := by omega
        have hne2m : (p.val - 6) % 3 ≠ 2 := by omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : (p.val - 6) / 3 < t.val
        · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
          simp [hd, hneq, h0, hmod]; rfl
        · by_cases heq : (p.val - 6) / 3 = t.val
          · have hbeq : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
            simp [hd, hbeq, hne0m, hne2m, hne0, hne1, hne3, hne4, hne5]; rfl
          · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
            simp [hd, hneq, hne0m, hne2m, hne0, hne1, hne3, hne4, hne5]; rfl
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = false := beq_false_of_ne (by omega)
        have hne0m : (p.val - 6) % 3 ≠ 0 := by omega
        have hne1m : (p.val - 6) % 3 ≠ 1 := by omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : (p.val - 6) / 3 < t.val
        · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
          have hnge : ¬ (t.val ≤ (p.val - 6) / 3) := by omega
          simp [hd, hneq, hnge, hne0m, hne1m, hne0, hne1, hne3, hne4, hne5]; rfl
        · by_cases heq : (p.val - 6) / 3 = t.val
          · have hbeq : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
            have hge : t.val ≤ (p.val - 6) / 3 := by omega
            simp [hd, hbeq, hge, h0, hmod]; rfl
          · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
            have hge : t.val ≤ (p.val - 6) / 3 := by omega
            simp [hd, hneq, hge, h0, hmod]; rfl
    · simp [h6, hlt, hne0, hne1, hne3, hne4, hne5]; rfl

theorem subStepL3_2_eq (k : Nat) :
    ∀ t : Fin (nA3 k), subStepL3 k t ⟨2, by decide⟩ = fun p => !(sub3StepAL k t p) := by
  intro t; funext p
  by_cases h6 : p.val < 6
  · have hAL := isALadGe3_base k (t.val + 1) p h6
    have hBL := isBLadLt3_base k t.val p h6
    have hCL := isCLadGe3_base k 0 p h6
    unfold subStepL3 stepIn3 state3 sub3StepAL isBPre3 isC3 partyRole3
    simp only [h6, hAL, hBL, hCL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> rfl | m + 6 => omega
  · have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
    have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold subStepL3 stepIn3 state3 sub3StepAL isALadGe3 isBPre3 isBLadLt3 isC3 isCLadGe3 partyRole3
    by_cases hlt : p.val < 6 + k
    · have h0 : 6 ≤ p.val := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      have hmod3 : (p.val - 6) % 3 = 0 ∨ (p.val - 6) % 3 = 1 ∨ (p.val - 6) % 3 = 2 := by omega
      rcases hmod3 with hmod | hmod | hmod
      · have hb0 : ((p.val - 6) % 3 == 0) = true := beq_iff_eq.mpr hmod
        have hne1m : (p.val - 6) % 3 ≠ 1 := by omega
        have hne2m : (p.val - 6) % 3 ≠ 2 := by omega
        simp only [hb0, ↓reduceIte]
        by_cases hd : (p.val - 6) / 3 < t.val
        · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
          have hnge : ¬ (t.val + 1 ≤ (p.val - 6) / 3) := by omega
          simp [hd, hneq, hnge, hne1m, hne2m, hne1, hne2, hne3, hne4, hne5]; rfl
        · by_cases heq : (p.val - 6) / 3 = t.val
          · have hbeq : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
            have hnge : ¬ (t.val + 1 ≤ (p.val - 6) / 3) := by omega
            simp [hd, hbeq, hnge, hne1m, hne2m, hne1, hne2, hne3, hne4, hne5]; rfl
          · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
            have hge : t.val + 1 ≤ (p.val - 6) / 3 := by omega
            simp [hd, hneq, hge, h0, hmod]; rfl
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = true := beq_iff_eq.mpr hmod
        have hne0m : (p.val - 6) % 3 ≠ 0 := by omega
        have hne2m : (p.val - 6) % 3 ≠ 2 := by omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : (p.val - 6) / 3 < t.val
        · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
          simp [hd, hneq, h0, hmod]; rfl
        · by_cases heq : (p.val - 6) / 3 = t.val
          · have hbeq : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
            simp [hd, hbeq, hne0m, hne2m, hne1, hne2, hne3, hne4, hne5]; rfl
          · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
            simp [hd, hneq, hne0m, hne2m, hne1, hne2, hne3, hne4, hne5]; rfl
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = false := beq_false_of_ne (by omega)
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : (p.val - 6) / 3 < t.val
        · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
          simp [hd, hneq, h0, hmod]; rfl
        · by_cases heq : (p.val - 6) / 3 = t.val
          · have hbeq : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
            simp [hd, hbeq, h0, hmod]; rfl
          · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
            simp [hd, hneq, h0, hmod]; rfl
    · simp [h6, hlt, hne1, hne2, hne3, hne4, hne5]; rfl

theorem subStepR3_2_eq (k : Nat) :
    ∀ t : Fin (nA3 k), subStepR3 k t ⟨2, by decide⟩ = fun p => !(sub3StepAR k t p) := by
  intro t; funext p
  by_cases h6 : p.val < 6
  · have hAL := isALadGe3_base k t.val p h6
    have hBL := isBLadLt3_base k t.val p h6
    have hCL := isCLadGe3_base k 0 p h6
    unfold subStepR3 stepIn3 state3 sub3StepAR isBPre3 isC3 partyRole3
    simp only [h6, hAL, hBL, hCL, ↓reduceDIte, Bool.or_false]
    rcases p with ⟨pv, hpv⟩; dsimp only at h6 ⊢
    match pv with | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> rfl | m + 6 => omega
  · have hne1 : (p.val == 1) = false := beq_false_of_ne (by omega)
    have hne2 : (p.val == 2) = false := beq_false_of_ne (by omega)
    have hne3 : (p.val == 3) = false := beq_false_of_ne (by omega)
    have hne4 : (p.val == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (p.val == 5) = false := beq_false_of_ne (by omega)
    unfold subStepR3 stepIn3 state3 sub3StepAR isALadGe3 isBPre3 isBLadLt3 isC3 isCLadGe3 partyRole3
    by_cases hlt : p.val < 6 + k
    · have h0 : 6 ≤ p.val := by omega
      simp only [h6, hlt, ↓reduceDIte, ↓reduceIte]
      have hmod3 : (p.val - 6) % 3 = 0 ∨ (p.val - 6) % 3 = 1 ∨ (p.val - 6) % 3 = 2 := by omega
      rcases hmod3 with hmod | hmod | hmod
      · have hb0 : ((p.val - 6) % 3 == 0) = true := beq_iff_eq.mpr hmod
        have hne1m : (p.val - 6) % 3 ≠ 1 := by omega
        have hne2m : (p.val - 6) % 3 ≠ 2 := by omega
        simp only [hb0, ↓reduceIte]
        by_cases hd : (p.val - 6) / 3 < t.val
        · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
          have hnge : ¬ (t.val ≤ (p.val - 6) / 3) := by omega
          simp [hd, hneq, hnge, hne1m, hne2m, hne1, hne2, hne3, hne4, hne5]; rfl
        · by_cases heq : (p.val - 6) / 3 = t.val
          · have hbeq : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
            have hge : t.val ≤ (p.val - 6) / 3 := by omega
            simp [hd, hbeq, hge, h0, hmod]; rfl
          · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
            have hge : t.val ≤ (p.val - 6) / 3 := by omega
            simp [hd, hneq, hge, h0, hmod]; rfl
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = true := beq_iff_eq.mpr hmod
        have hne0m : (p.val - 6) % 3 ≠ 0 := by omega
        have hne2m : (p.val - 6) % 3 ≠ 2 := by omega
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : (p.val - 6) / 3 < t.val
        · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
          simp [hd, hneq, h0, hmod]; rfl
        · by_cases heq : (p.val - 6) / 3 = t.val
          · have hbeq : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
            simp [hd, hbeq, hne0m, hne2m, hne1, hne2, hne3, hne4, hne5]; rfl
          · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
            simp [hd, hneq, hne0m, hne2m, hne1, hne2, hne3, hne4, hne5]; rfl
      · have hb0 : ((p.val - 6) % 3 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((p.val - 6) % 3 == 1) = false := beq_false_of_ne (by omega)
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : (p.val - 6) / 3 < t.val
        · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne (by omega)
          simp [hd, hneq, h0, hmod]; rfl
        · by_cases heq : (p.val - 6) / 3 = t.val
          · have hbeq : ((p.val - 6) / 3 == t.val) = true := beq_iff_eq.mpr heq
            simp [hd, hbeq, h0, hmod]; rfl
          · have hneq : ((p.val - 6) / 3 == t.val) = false := beq_false_of_ne heq
            simp [hd, hneq, h0, hmod]; rfl
    · simp [h6, hlt, hne1, hne2, hne3, hne4, hne5]; rfl

/-- Exact polymorphic holographic validity of `k24_3ladder_G1` over ANY `OrderedWeightMonoid W`
    (covering `RatWeight`, `Nat`, `Int`, etc.) for ALL `k : Nat`. -/
theorem family3_valid_W {W : Type u} [OrderedWeightMonoid W]
    (k : Nat) {V : Nat}
    (edges : List (Fin V × Fin V × W))
    (hw : ∀ e ∈ edges, (0 : W) ≤ e.2.2)
    (bdyRegion : Fin V → Option (Fin (6 + k + 1))) :
    closedFormRHS3 k (minCutEntropy edges bdyRegion) ≤
      closedFormLHS3 k (minCutEntropy edges bdyRegion) := by
  let S := minCutEntropy edges bdyRegion
  have htr := hetero_transducer_minCutEntropy_inequality
    (fun _ => Fin 6) (fun _ => phiK24Pseudometric) (fun _ => 3) (fun _ => 3)
    (fun _ => 1) (fun _ _ => 1) capG1Alpha
    initK24Vec (fun _ => stepK24Of3Vec) (fun _ => capG1Vec) (nA3 k)
    initK24Vec_valid (fun _ _ => stepK24_3Vec_valid) capG1Vec_valid
    (subInitL3 k) (subStepL3 k) (subCapL3 k)
    (subInitR3 k) (subStepR3 k) (subCapR3 k)
    (family3_transducer_bdy k) edges hw bdyRegion
  have hInitL := subInitL3_eq_base k
  have hInitR := subInitR3_eq_base k
  have hCapL := subCapL3_eq_base k
  have hCapR_idx := subCapR3_eq_base k
  have hStepL0 := subStepL3_0_eq k
  have hStepR0 := subStepR3_0_eq k
  have hStepL1 := subStepL3_1_eq k
  have hStepR1 := subStepR3_1_eq k
  have hStepL2 := subStepL3_2_eq k
  have hStepR2 := subStepR3_2_eq k
  -- Assemble in `OrderedWeightMonoid W` and cancel unused trailing B/C wires depending on `k % 3`:
  have hS_compl : ∀ X : Fin (6 + k + 1) → Bool, S (fun p => !(X p)) = S X :=
    fun X => minCutEntropy_compl_eq edges bdyRegion X
  have hL_init_cap :
      sumFinW 4 (fun i => nsmulW 1 (S (subInitL3 k i))) +
      sumFinW 6 (fun i => nsmulW (capG1Alpha i) (S (subCapL3 k i))) =
      evalWeightedTerms S (listOfFin 10 (fun i => (w3BaseL i, sub3BaseL k i))) := by
    let b (n : Nat) (hn : n < 10) : W := S (sub3BaseL k ⟨n, hn⟩)
    have h1 : sumFinW 4 (fun i => nsmulW 1 (S (subInitL3 k i))) +
        sumFinW 6 (fun i => nsmulW (capG1Alpha i) (S (subCapL3 k i))) =
        ((((0 + (0 + b 0 (by decide))) + (0 + b 1 (by decide))) + (0 + b 2 (by decide))) + (0 + b 3 (by decide))) +
        ((((((0 + (0 + b 4 (by decide))) + ((0 + b 5 (by decide)) + b 5 (by decide))) +
          (0 + b 6 (by decide))) + (0 + b 7 (by decide))) + (0 + b 8 (by decide))) + (0 + b 9 (by decide))) := by
      simp only [sumFinW, hInitL, hCapL]; rfl
    have h2 : evalWeightedTerms S (listOfFin 10 (fun i => (w3BaseL i, sub3BaseL k i))) =
        ((((((((((0 + (0 + b 0 (by decide))) + (0 + b 1 (by decide))) + (0 + b 2 (by decide))) +
          (0 + b 3 (by decide))) + (0 + b 4 (by decide))) + ((0 + b 5 (by decide)) + b 5 (by decide))) +
          (0 + b 6 (by decide))) + (0 + b 7 (by decide))) + (0 + b 8 (by decide))) + (0 + b 9 (by decide))) := by
      rw [evalWeightedTerms_listOfFin]; rfl
    rw [h1, h2]; simp only [owm_zero_add, owm_add_assoc]
  have hR_init_cap :
      sumFinW 2 (fun j => S (subInitR3 k j)) + sumFinW 12 (fun j => S (subCapR3 k j)) =
      evalWeightedTerms S (listOfFin 12 (fun j => (w3BaseR j, sub3BaseR k j))) := by
    let r (n : Nat) (hn : n < 12) : W := S (sub3BaseR k ⟨n, hn⟩)
    have h1 : sumFinW 2 (fun j => S (subInitR3 k j)) + sumFinW 12 (fun j => S (subCapR3 k j)) =
        ((0 + r 0 (by decide)) + r 0 (by decide)) +
        ((((((((((((0 + r 1 (by decide)) + r 2 (by decide)) + r 3 (by decide)) + r 4 (by decide)) +
          r 5 (by decide)) + r 6 (by decide)) + r 7 (by decide)) + r 8 (by decide)) +
          r 8 (by decide)) + r 9 (by decide)) + r 10 (by decide)) + r 11 (by decide)) := by
      simp only [sumFinW, hInitR, hCapR_idx]; rfl
    have h2 : evalWeightedTerms S (listOfFin 12 (fun j => (w3BaseR j, sub3BaseR k j))) =
        ((((((((((((0 + ((0 + r 0 (by decide)) + r 0 (by decide))) + (0 + r 1 (by decide))) +
          (0 + r 2 (by decide))) + (0 + r 3 (by decide))) + (0 + r 4 (by decide))) +
          (0 + r 5 (by decide))) + (0 + r 6 (by decide))) + (0 + r 7 (by decide))) +
          ((0 + r 8 (by decide)) + r 8 (by decide))) + (0 + r 9 (by decide))) +
          (0 + r 10 (by decide))) + (0 + r 11 (by decide))) := by
      rw [evalWeightedTerms_listOfFin]; rfl
    rw [h1, h2]; simp only [owm_zero_add, owm_add_assoc]
  let fBL (t : Nat) : W := S (fun p => isZRem3 k (t + 1) p || isBPre3 k (t + 1) p)
  let fBR (t : Nat) : W := S (fun p => isZRem3 k (t + 1) p || isBPre3 k t p)
  let fCL (t : Nat) : W := S (fun p => (p.val == 4) || (p.val == 5) || isA3 k p || isBPre3 k t p || isCLadGe3 k (t + 1) p || (p.val == 3))
  let fCR (t : Nat) : W := S (fun p => (p.val == 4) || (p.val == 5) || isA3 k p || isBPre3 k t p || isCLadGe3 k t p || (p.val == 3))
  have hStepL_split :
      sumFinW (nA3 k) (fun t => sumFinW 3 (fun i => nsmulW 1 (S (subStepL3 k t i)))) =
      (sumFinW (nA3 k) (fun t => fBL t.val) + sumFinW (nA3 k) (fun t => fCL t.val)) +
      sumFinW (nA3 k) (fun t => S (sub3StepAL k t)) := by
    rw [← sumFinW_add, ← sumFinW_add]
    apply sumFinW_congr; intro t
    simp only [sumFinW, nsmulW_one, owm_zero_add]
    change (S (subStepL3 k t ⟨0, by decide⟩) + S (subStepL3 k t ⟨1, by decide⟩)) + S (subStepL3 k t ⟨2, by decide⟩) = _
    rw [hStepL0 t, hStepL1 t, hStepL2 t, hS_compl, hS_compl, hS_compl]
  have hStepR_split :
      sumFinW (nA3 k) (fun t => sumFinW 3 (fun j => S (subStepR3 k t j))) =
      (sumFinW (nA3 k) (fun t => fBR t.val) + sumFinW (nA3 k) (fun t => fCR t.val)) +
      sumFinW (nA3 k) (fun t => S (sub3StepAR k t)) := by
    rw [← sumFinW_add, ← sumFinW_add]
    apply sumFinW_congr; intro t
    simp only [sumFinW, owm_zero_add]
    change (S (subStepR3 k t ⟨0, by decide⟩) + S (subStepR3 k t ⟨1, by decide⟩)) + S (subStepR3 k t ⟨2, by decide⟩) = _
    rw [hStepR0 t, hStepR1 t, hStepR2 t, hS_compl, hS_compl, hS_compl]
  have hreorg : ∀ (i0 b0 c0 a0 cap0 : W), (i0 + ((b0 + c0) + a0)) + cap0 = (((i0 + cap0) + a0) + b0) + c0 := by
    intro i0 b0 c0 a0 cap0
    have step1 : (i0 + ((b0 + c0) + a0)) + cap0 = (i0 + cap0) + ((b0 + c0) + a0) := by
      rw [owm_add_assoc, owm_add_comm ((b0 + c0) + a0) cap0, ← owm_add_assoc]
    rw [step1, owm_add_comm (b0 + c0) a0, ← owm_add_assoc (i0 + cap0) a0 (b0 + c0), ← owm_add_assoc]
  change ((sumFinW 2 (fun j => S (subInitR3 k j)) +
      sumFinW (nA3 k) (fun t => sumFinW 3 (fun j => S (subStepR3 k t j)))) +
      sumFinW 12 (fun j => S (subCapR3 k j))) ≤
    ((sumFinW 4 (fun i => nsmulW 1 (S (subInitL3 k i))) +
      sumFinW (nA3 k) (fun t => sumFinW 3 (fun i => nsmulW 1 (S (subStepL3 k t i))))) +
      sumFinW 6 (fun i => nsmulW (capG1Alpha i) (S (subCapL3 k i)))) at htr
  rw [hStepR_split, hStepL_split, hreorg, hreorg, hR_init_cap, hL_init_cap] at htr
  change evalWeightedTerms S (termsR3 k) ≤ evalWeightedTerms S (termsL3 k)
  unfold termsR3 termsL3
  rw [evalWeightedTerms_append, evalWeightedTerms_append, evalWeightedTerms_append,
      evalWeightedTerms_append, evalWeightedTerms_append, evalWeightedTerms_append]
  have hStepEval : ∀ (m : Nat) (f : Fin m → Fin (6 + k + 1) → Bool),
      evalWeightedTerms S (listOfFin m (fun t => (1, f t))) = sumFinW m (fun t => S (f t)) := by
    intro m f; rw [evalWeightedTerms_listOfFin]; exact sumFinW_congr m _ _ (fun t => nsmulW_one (S (f t)))
  rw [hStepEval, hStepEval, hStepEval, hStepEval, hStepEval, hStepEval]
  have hcast_sum : ∀ {m n : Nat} (h : m = n) (g : Nat → W),
      sumFinW m (fun t => g t.val) = sumFinW n (fun t => g t.val) := by
    intro m n h g; subst h; rfl
  have hsplit_sum : ∀ {m n : Nat} (h : m = n + 1) (g : Nat → W),
      sumFinW m (fun t => g t.val) = sumFinW n (fun t => g t.val) + g n := by
    intro m n h g; subst h; rfl
  have hmod3 : (nA3 k = nB3 k ∧ nB3 k = nC3 k) ∨
               (nA3 k = nB3 k + 1 ∧ nB3 k = nC3 k) ∨
               (nA3 k = nB3 k ∧ nB3 k = nC3 k + 1) := by
    unfold nA3 nB3 nC3; omega
  have hC_last_eq : ∀ (h : nA3 k = nC3 k + 1), fCL (nC3 k) = fCR (nC3 k) := by
    intro h; dsimp only [fCL, fCR]; congr 1; funext p; unfold isCLadGe3
    have hno : ¬ (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 3 = 2 ∧ (p.val - 6) / 3 = nC3 k) := by
      unfold nA3 nC3 at *; omega
    by_cases h1 : 6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 3 = 2 ∧ nC3 k ≤ (p.val - 6) / 3
    · have h2 : 6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 3 = 2 ∧ nC3 k + 1 ≤ (p.val - 6) / 3 := by omega
      simp [h1, h2]
    · have h2 : ¬ (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 3 = 2 ∧ nC3 k + 1 ≤ (p.val - 6) / 3) := by omega
      simp [h1, h2]
  have hB_last_eq : ∀ (h : nA3 k = nB3 k + 1), fBL (nB3 k) = fBR (nB3 k) := by
    intro h; dsimp only [fBL, fBR]; congr 1; funext p; unfold isBPre3 isBLadLt3
    have hno : ¬ (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 3 = 1 ∧ (p.val - 6) / 3 = nB3 k) := by
      unfold nA3 nB3 at *; omega
    by_cases h1 : 6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 3 = 1 ∧ (p.val - 6) / 3 < nB3 k
    · have h2 : 6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 3 = 1 ∧ (p.val - 6) / 3 < nB3 k + 1 := by omega
      simp [h1, h2]
    · have h2 : ¬ (6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 3 = 1 ∧ (p.val - 6) / 3 < nB3 k + 1) := by omega
      simp [h1, h2]
  rcases hmod3 with ⟨hab, hbc⟩ | ⟨hab, hbc⟩ | ⟨hab, hbc⟩
  · -- `k % 3 = 0`: `nA = nB = nC`, exact equality!
    have h1 := hcast_sum hab fBL; have h2 := hcast_sum hab fBR
    have h3 := hcast_sum (hab.trans hbc) fCL; have h4 := hcast_sum (hab.trans hbc) fCR
    rw [h1, h2, h3, h4] at htr; exact htr
  · -- `k % 3 = 1`: `nA = nB + 1 = nC + 1`, cancel trailing C-wire then trailing B-wire!
    have hac : nA3 k = nC3 k + 1 := by omega
    rw [hsplit_sum hac fCL, hsplit_sum hac fCR, hC_last_eq hac] at htr
    rw [← owm_add_assoc, ← owm_add_assoc] at htr
    have htr1 := OrderedWeightMonoid.le_of_add_le_add_right htr
    rw [hsplit_sum hab fBL, hsplit_sum hab fBR, hB_last_eq hab] at htr1
    have hswap : ∀ (x y z w : W), ((x + (y + z)) + w) = ((x + y) + w) + z := by
      intro x y z w; rw [← owm_add_assoc x y z, owm_add_assoc (x + y) z w, owm_add_comm z w, ← owm_add_assoc]
    rw [hswap, hswap] at htr1
    exact OrderedWeightMonoid.le_of_add_le_add_right htr1
  · -- `k % 3 = 2`: `nA = nB = nC + 1`, cancel trailing C-wire!
    have hac : nA3 k = nC3 k + 1 := by omega
    rw [hcast_sum hab fBL, hcast_sum hab fBR, hsplit_sum hac fCL, hsplit_sum hac fCR, hC_last_eq hac] at htr
    rw [← owm_add_assoc, ← owm_add_assoc] at htr
    exact OrderedWeightMonoid.le_of_add_le_add_right htr

theorem family3_valid_rat (k : Nat) {V : Nat}
    (edges : List (Fin V × Fin V × RatWeight))
    (hw : ∀ e ∈ edges, (0 : RatWeight) ≤ e.2.2)
    (bdyRegion : Fin V → Option (Fin (6 + k + 1))) :
    closedFormRHS3 k (minCutEntropy edges bdyRegion) ≤
      closedFormLHS3 k (minCutEntropy edges bdyRegion) :=
  family3_valid_W k edges hw bdyRegion

theorem family3_valid_nat (k : Nat) {V : Nat}
    (edges : List (Fin V × Fin V × Nat))
    (bdyRegion : Fin V → Option (Fin (6 + k + 1))) :
    closedFormRHS3 k (minCutEntropy edges bdyRegion) ≤
      closedFormLHS3 k (minCutEntropy edges bdyRegion) :=
  family3_valid_W k edges (fun _ _ => Nat.zero_le _) bdyRegion

end HECK24

end

end Papers.hec_ladder_facets
