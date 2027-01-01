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

public import Papers.hec_ladder_facets.StarBasis

/-!
# Shared Base `k = 0` Facet `G_1` and Exact `42 × 42` Even-Parity Invertibility

Proves that any integer functional `D` on `Fin (6 + k) → Bool` vanishing on all Bell pairs,
on the 41 lifted saturating stars of the `N = 6` base facet `G_1`, and on the lifted anchor
subset `M_anchor = {0, 1, 2, 4}` (1-based `{1, 2, 3, 5}`, where `⟨G_1, W_anchor⟩ = -4`)
must vanish on ALL 42 lifted base even-cardinality subsets (`|M_0| ∈ {4, 6}`) of `{0..5, O}`.

Shared verbatim by BOTH `Family2Ladder` and `Family3Ladder`.
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

/-! ## 1. Base `G_1` Definition on `Fin 7` -/

/-- Auxiliary definition `g1Sub` in `BaseG1`. -/
def g1Sub (mask : Nat) (p : Fin 7) : Bool :=
  mask.testBit p.val

/-- Auxiliary definition `baseG1TermsL` in `BaseG1`. -/
def baseG1TermsL : List (Nat × (Fin 7 → Bool)) :=
  [(1, g1Sub 12), (2, g1Sub 19), (1, g1Sub 49), (1, g1Sub 50), (1, g1Sub 52),
   (1, g1Sub 56), (1, g1Sub 39), (1, g1Sub 43), (1, g1Sub 45), (1, g1Sub 46)]

/-- Auxiliary definition `baseG1TermsR` in `BaseG1`. -/
def baseG1TermsR : List (Nat × (Fin 7 → Bool)) :=
  [(1, g1Sub 1), (1, g1Sub 2), (1, g1Sub 4), (1, g1Sub 8), (1, g1Sub 17),
   (1, g1Sub 18), (2, g1Sub 48), (1, g1Sub 35), (2, g1Sub 44),
   (1, g1Sub 47), (1, g1Sub 55), (1, g1Sub 59)]

/-- Auxiliary definition `baseG1LHS` in `BaseG1`. -/
def baseG1LHS (S : (Fin 7 → Bool) → Nat) : Nat :=
  evalWeightedTerms S baseG1TermsL

/-- Auxiliary definition `baseG1RHS` in `BaseG1`. -/
def baseG1RHS (S : (Fin 7 → Bool) → Nat) : Nat :=
  evalWeightedTerms S baseG1TermsR

/-! ## 2. Lifting Base `Fin 7` Weights to `Fin (6 + k + 1)` -/

/-- Lift a 7-party star weight vector `w0 : Fin 7 → Nat` to `{0, 1, 2, 3, 4, 5, 6 + k} ⊆ Fin (6 + k + 1)`. -/
def liftBaseWeight (k : Nat) (w0 : Fin 7 → Nat) (p : Fin (6 + k + 1)) : Nat :=
  if h : p.val < 6 then w0 ⟨p.val, by omega⟩
  else if p.val = 6 + k then w0 ⟨6, by decide⟩
  else 0

theorem liftBaseWeight_eq_tupleWeight (k : Nat) (w0 : Fin 7 → Nat) :
    liftBaseWeight k w0 = tupleWeight (liftBaseParty k) w0 := by
  funext ⟨pv, hpv⟩
  unfold liftBaseWeight tupleWeight
  by_cases h6 : pv < 6
  · simp only [h6, ↓reduceDIte]
    have hsum : sumFin 7 (fun i : Fin 7 => if liftBaseParty k i == ⟨pv, hpv⟩ then w0 i else 0) =
        sumFin 7 (fun i : Fin 7 => if i == ⟨pv, by omega⟩ then w0 i else 0) := by
      apply sumFin_congr; intro i
      unfold liftBaseParty
      by_cases hi : i.val < 6
      · simp only [hi, ↓reduceDIte]
        by_cases heq : i.val = pv
        · have h1 : (⟨i.val, by omega⟩ : Fin (6 + k + 1)) = ⟨pv, hpv⟩ := Fin.ext heq
          have h2 : i = ⟨pv, by omega⟩ := Fin.ext heq
          rw [h1, h2]; simp
        · have h1 : (⟨i.val, by omega⟩ : Fin (6 + k + 1)) ≠ ⟨pv, hpv⟩ := fun h => heq (congrArg Fin.val h)
          have h2 : i ≠ ⟨pv, by omega⟩ := fun h => heq (congrArg Fin.val h)
          simp [beq_false_of_ne h1, beq_false_of_ne h2]
      · simp only [hi, ↓reduceDIte]
        have h1 : (⟨6 + k, by omega⟩ : Fin (6 + k + 1)) ≠ ⟨pv, hpv⟩ := fun h => by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        have h2 : i ≠ ⟨pv, by omega⟩ := fun h => by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [beq_false_of_ne h1, beq_false_of_ne h2]
    rw [hsum, sumFin_ite_eq ⟨pv, by omega⟩ w0]
  · simp only [h6, ↓reduceDIte]
    by_cases hO : pv = 6 + k
    · subst hO
      simp only [↓reduceIte]
      have hsum : sumFin 7 (fun i : Fin 7 => if liftBaseParty k i == ⟨6 + k, hpv⟩ then w0 i else 0) =
          sumFin 7 (fun i : Fin 7 => if i == ⟨6, by decide⟩ then w0 i else 0) := by
        apply sumFin_congr; intro i
        unfold liftBaseParty
        by_cases hi : i.val < 6
        · simp only [hi, ↓reduceDIte]
          have h1 : (⟨i.val, by omega⟩ : Fin (6 + k + 1)) ≠ ⟨6 + k, hpv⟩ := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          have h2 : i ≠ ⟨6, by decide⟩ := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          rw [beq_false_of_ne h1, beq_false_of_ne h2]
        · have hi6 : i.val = 6 := by omega
          have h2 : i = ⟨6, by decide⟩ := Fin.ext hi6
          simp only [hi, ↓reduceDIte]
          rw [h2]; simp
      rw [hsum, sumFin_ite_eq ⟨6, by decide⟩ w0]
    · simp only [hO, ↓reduceIte]
      have h0 : sumFin 7 (fun i : Fin 7 => if liftBaseParty k i == ⟨pv, hpv⟩ then w0 i else 0) =
          sumFin 7 (fun _ => 0) := by
        apply sumFin_congr; intro i
        unfold liftBaseParty
        by_cases hi : i.val < 6
        · simp only [hi, ↓reduceDIte]
          have h1 : (⟨i.val, by omega⟩ : Fin (6 + k + 1)) ≠ ⟨pv, hpv⟩ := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [beq_false_of_ne h1]
        · simp only [hi, ↓reduceDIte]
          have h1 : (⟨6 + k, by omega⟩ : Fin (6 + k + 1)) ≠ ⟨pv, hpv⟩ := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; exact hO hv.symm
          simp [beq_false_of_ne h1]
      rw [h0, sumFin_zero]

theorem starEntropy_liftBaseWeight (k : Nat) (w0 : Fin 7 → Nat) (X : Fin (6 + k + 1) → Bool) :
    starEntropy (liftBaseWeight k w0) X = starEntropy w0 (fun q => X (liftBaseParty k q)) := by
  rw [liftBaseWeight_eq_tupleWeight, starEntropy_tupleWeight]
  rfl

/-! ## 3. The 42 Even Base Subsets and Exact 41 Saturating Stars of `G_1` -/

/-- Auxiliary definition `baseG1Mask42` in `BaseG1`. -/
def baseG1Mask42 (j : Fin 42) : Nat :=
  match j.val with

  | 0 => 15
  | 1 => 23
  | 2 => 39
  | 3 => 71
  | 4 => 27
  | 5 => 43
  | 6 => 75
  | 7 => 51
  | 8 => 83
  | 9 => 99
  | 10 => 29
  | 11 => 45
  | 12 => 77
  | 13 => 53
  | 14 => 85
  | 15 => 101
  | 16 => 57
  | 17 => 89
  | 18 => 105
  | 19 => 113
  | 20 => 30
  | 21 => 46
  | 22 => 78
  | 23 => 54
  | 24 => 86
  | 25 => 102
  | 26 => 58
  | 27 => 90
  | 28 => 106
  | 29 => 114
  | 30 => 60
  | 31 => 92
  | 32 => 108
  | 33 => 116
  | 34 => 120
  | 35 => 63
  | 36 => 95
  | 37 => 111
  | 38 => 119
  | 39 => 123
  | 40 => 125
  | _ => 126

/-- Auxiliary definition `baseG1Pred42` in `BaseG1`. -/
def baseG1Pred42 (j : Fin 42) (q : Fin 7) : Bool :=
  (baseG1Mask42 j).testBit q.val

/-- Auxiliary definition `baseG1AnchorIdx` in `BaseG1`. -/
def baseG1AnchorIdx : Fin 42 := ⟨1, by decide⟩

/-- Auxiliary definition `baseG1StarWeight` in `BaseG1`. -/
def baseG1StarWeight (i : Fin 41) : Fin 7 → Nat :=
  match i.val with
  | 0 => fun q => match q.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 0 | 5 => 0 | _ => 0
  | 1 => fun q => match q.val with | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 1 | _ => 0
  | 2 => fun q => match q.val with | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 0 | _ => 1
  | 3 => fun q => match q.val with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 0 | 5 => 0 | _ => 1
  | 4 => fun q => match q.val with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 1 | _ => 0
  | 5 => fun q => match q.val with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 0 | 5 => 1 | _ => 1
  | 6 => fun q => match q.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 1 | _ => 0
  | 7 => fun q => match q.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1 | _ => 1
  | 8 => fun q => match q.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 0 | 5 => 0 | _ => 1
  | 9 => fun q => match q.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 1 | _ => 0
  | 10 => fun q => match q.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 0 | 5 => 1 | _ => 1
  | 11 => fun q => match q.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 1 | _ => 0
  | 12 => fun q => match q.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1 | _ => 1
  | 13 => fun q => match q.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 0 | _ => 1
  | 14 => fun q => match q.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 1 | _ => 1
  | 15 => fun q => match q.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 1 | _ => 1
  | 16 => fun q => match q.val with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 0 | 5 => 0 | _ => 1
  | 17 => fun q => match q.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 2 | 5 => 1 | _ => 0
  | 18 => fun q => match q.val with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 0 | 5 => 1 | _ => 1
  | 19 => fun q => match q.val with | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 0
  | 20 => fun q => match q.val with | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 0 | 5 => 1 | _ => 1
  | 21 => fun q => match q.val with | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 2 | 5 => 1 | _ => 1
  | 22 => fun q => match q.val with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 2 | _ => 0
  | 23 => fun q => match q.val with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 0 | _ => 2
  | 24 => fun q => match q.val with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 0 | 5 => 1 | _ => 1
  | 25 => fun q => match q.val with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 0 | 4 => 1 | 5 => 1 | _ => 1
  | 26 => fun q => match q.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 2 | 4 => 1 | 5 => 1 | _ => 1
  | 27 => fun q => match q.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 2 | _ => 0
  | 28 => fun q => match q.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 0 | _ => 2
  | 29 => fun q => match q.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 1 | 4 => 0 | 5 => 1 | _ => 1
  | 30 => fun q => match q.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1 | 5 => 1 | _ => 1
  | 31 => fun q => match q.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 1 | 5 => 1 | _ => 1
  | 32 => fun q => match q.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 1
  | 33 => fun q => match q.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 3 | _ => 0
  | 34 => fun q => match q.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 0 | _ => 3
  | 35 => fun q => match q.val with | 0 => 1 | 1 => 1 | 2 => 3 | 3 => 0 | 4 => 1 | 5 => 1 | _ => 1
  | 36 => fun q => match q.val with | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 1 | 5 => 1 | _ => 1
  | 37 => fun q => match q.val with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 3 | _ => 1
  | 38 => fun q => match q.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 3 | _ => 1
  | 39 => fun q => match q.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 0 | 5 => 1 | _ => 1
  | _ => fun q => match q.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 1

/-- Auxiliary definition `baseG1StarScale` in `BaseG1`. -/
def baseG1StarScale (i : Fin 41) : Int :=
  match i.val with
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 4
  | 17 => 4
  | 18 => 4
  | 19 => 4
  | 20 => 4
  | 21 => 4
  | 22 => 4
  | 23 => 4
  | 24 => 4
  | 25 => 4
  | 26 => 4
  | 27 => 4
  | 28 => 4
  | 29 => 4
  | 30 => 4
  | 31 => 4
  | 32 => 4
  | 33 => 8
  | 34 => 8
  | 35 => 8
  | 36 => 8
  | 37 => 8
  | 38 => 8
  | 39 => 8
  | _ => 16

/-- All 41 base stars strictly saturate `G_1`. -/
theorem baseG1Star_saturates_G1 :
    ∀ i : Fin 41,
      baseG1LHS (starEntropy (baseG1StarWeight i)) =
        baseG1RHS (starEntropy (baseG1StarWeight i)) := by
  decide

/-- Auxiliary definition `baseG1PairCoeff` in `BaseG1`. -/
def baseG1PairCoeff (i : Fin 41) (a b : Fin 7) : Int :=
  match i.val with
  | 0 => match a.val, b.val with | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1 | 1, 2 => 1 | 1, 3 => 1 | 2, 3 => 1 | _, _ => 0
  | 1 => match a.val, b.val with | 0, 1 => 1 | 0, 4 => 1 | 0, 5 => 1 | 1, 4 => 1 | 1, 5 => 1 | 4, 5 => 1 | _, _ => 0
  | 2 => match a.val, b.val with | 0, 1 => 1 | 0, 4 => 1 | 0, 6 => 1 | 1, 4 => 1 | 1, 6 => 1 | 4, 6 => 1 | _, _ => 0
  | 3 => match a.val, b.val with | 0, 2 => 1 | 0, 3 => 1 | 0, 6 => 1 | 2, 3 => 1 | 2, 6 => 1 | 3, 6 => 1 | _, _ => 0
  | 4 => match a.val, b.val with | 0, 2 => 1 | 0, 4 => 1 | 0, 5 => 1 | 2, 4 => 1 | 2, 5 => 1 | 4, 5 => 1 | _, _ => 0
  | 5 => match a.val, b.val with | 0, 2 => 1 | 0, 5 => 1 | 0, 6 => 1 | 2, 5 => 1 | 2, 6 => 1 | 5, 6 => 1 | _, _ => 0
  | 6 => match a.val, b.val with | 0, 3 => 1 | 0, 4 => 1 | 0, 5 => 1 | 3, 4 => 1 | 3, 5 => 1 | 4, 5 => 1 | _, _ => 0
  | 7 => match a.val, b.val with | 0, 3 => 1 | 0, 5 => 1 | 0, 6 => 1 | 3, 5 => 1 | 3, 6 => 1 | 5, 6 => 1 | _, _ => 0
  | 8 => match a.val, b.val with | 1, 2 => 1 | 1, 3 => 1 | 1, 6 => 1 | 2, 3 => 1 | 2, 6 => 1 | 3, 6 => 1 | _, _ => 0
  | 9 => match a.val, b.val with | 1, 2 => 1 | 1, 4 => 1 | 1, 5 => 1 | 2, 4 => 1 | 2, 5 => 1 | 4, 5 => 1 | _, _ => 0
  | 10 => match a.val, b.val with | 1, 2 => 1 | 1, 5 => 1 | 1, 6 => 1 | 2, 5 => 1 | 2, 6 => 1 | 5, 6 => 1 | _, _ => 0
  | 11 => match a.val, b.val with | 1, 3 => 1 | 1, 4 => 1 | 1, 5 => 1 | 3, 4 => 1 | 3, 5 => 1 | 4, 5 => 1 | _, _ => 0
  | 12 => match a.val, b.val with | 1, 3 => 1 | 1, 5 => 1 | 1, 6 => 1 | 3, 5 => 1 | 3, 6 => 1 | 5, 6 => 1 | _, _ => 0
  | 13 => match a.val, b.val with | 2, 3 => 1 | 2, 4 => 1 | 2, 6 => 1 | 3, 4 => 1 | 3, 6 => 1 | 4, 6 => 1 | _, _ => 0
  | 14 => match a.val, b.val with | 2, 4 => 1 | 2, 5 => 1 | 2, 6 => 1 | 4, 5 => 1 | 4, 6 => 1 | 5, 6 => 1 | _, _ => 0
  | 15 => match a.val, b.val with | 3, 4 => 1 | 3, 5 => 1 | 3, 6 => 1 | 4, 5 => 1 | 4, 6 => 1 | 5, 6 => 1 | _, _ => 0
  | 16 => match a.val, b.val with | 0, 1 => 1 | 0, 2 => 3 | 0, 3 => 1 | 0, 6 => 1 | 1, 2 => 3 | 1, 3 => 1 | 1, 6 => 1 | 2, 3 => 3 | 2, 6 => 3 | 3, 6 => 1 | _, _ => 0
  | 17 => match a.val, b.val with | 0, 1 => 1 | 0, 2 => 1 | 0, 4 => 3 | 0, 5 => 1 | 1, 2 => 1 | 1, 4 => 3 | 1, 5 => 1 | 2, 4 => 3 | 2, 5 => 1 | 4, 5 => 3 | _, _ => 0
  | 18 => match a.val, b.val with | 0, 1 => 1 | 0, 2 => 3 | 0, 5 => 1 | 0, 6 => 1 | 1, 2 => 3 | 1, 5 => 1 | 1, 6 => 1 | 2, 5 => 3 | 2, 6 => 3 | 5, 6 => 1 | _, _ => 0
  | 19 => match a.val, b.val with | 0, 1 => 1 | 0, 3 => 1 | 0, 4 => 3 | 0, 5 => 1 | 1, 3 => 1 | 1, 4 => 3 | 1, 5 => 1 | 3, 4 => 3 | 3, 5 => 1 | 4, 5 => 3 | _, _ => 0
  | 20 => match a.val, b.val with | 0, 1 => 1 | 0, 3 => 3 | 0, 5 => 1 | 0, 6 => 1 | 1, 3 => 3 | 1, 5 => 1 | 1, 6 => 1 | 3, 5 => 3 | 3, 6 => 3 | 5, 6 => 1 | _, _ => 0
  | 21 => match a.val, b.val with | 0, 1 => 1 | 0, 4 => 3 | 0, 5 => 1 | 0, 6 => 1 | 1, 4 => 3 | 1, 5 => 1 | 1, 6 => 1 | 4, 5 => 3 | 4, 6 => 3 | 5, 6 => 1 | _, _ => 0
  | 22 => match a.val, b.val with | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 1 | 0, 5 => 3 | 2, 3 => 1 | 2, 4 => 1 | 2, 5 => 3 | 3, 4 => 1 | 3, 5 => 3 | 4, 5 => 3 | _, _ => 0
  | 23 => match a.val, b.val with | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 1 | 0, 6 => 3 | 2, 3 => 1 | 2, 4 => 1 | 2, 6 => 3 | 3, 4 => 1 | 3, 6 => 3 | 4, 6 => 3 | _, _ => 0
  | 24 => match a.val, b.val with | 0, 2 => 3 | 0, 3 => 3 | 0, 5 => 3 | 0, 6 => 3 | 2, 3 => 1 | 2, 5 => 1 | 2, 6 => 1 | 3, 5 => 1 | 3, 6 => 1 | 5, 6 => 1 | _, _ => 0
  | 25 => match a.val, b.val with | 0, 2 => 3 | 0, 4 => 1 | 0, 5 => 1 | 0, 6 => 1 | 2, 4 => 3 | 2, 5 => 3 | 2, 6 => 3 | 4, 5 => 1 | 4, 6 => 1 | 5, 6 => 1 | _, _ => 0
  | 26 => match a.val, b.val with | 0, 3 => 3 | 0, 4 => 1 | 0, 5 => 1 | 0, 6 => 1 | 3, 4 => 3 | 3, 5 => 3 | 3, 6 => 3 | 4, 5 => 1 | 4, 6 => 1 | 5, 6 => 1 | _, _ => 0
  | 27 => match a.val, b.val with | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 1 | 1, 5 => 3 | 2, 3 => 1 | 2, 4 => 1 | 2, 5 => 3 | 3, 4 => 1 | 3, 5 => 3 | 4, 5 => 3 | _, _ => 0
  | 28 => match a.val, b.val with | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 1 | 1, 6 => 3 | 2, 3 => 1 | 2, 4 => 1 | 2, 6 => 3 | 3, 4 => 1 | 3, 6 => 3 | 4, 6 => 3 | _, _ => 0
  | 29 => match a.val, b.val with | 1, 2 => 3 | 1, 3 => 3 | 1, 5 => 3 | 1, 6 => 3 | 2, 3 => 1 | 2, 5 => 1 | 2, 6 => 1 | 3, 5 => 1 | 3, 6 => 1 | 5, 6 => 1 | _, _ => 0
  | 30 => match a.val, b.val with | 1, 2 => 3 | 1, 4 => 1 | 1, 5 => 1 | 1, 6 => 1 | 2, 4 => 3 | 2, 5 => 3 | 2, 6 => 3 | 4, 5 => 1 | 4, 6 => 1 | 5, 6 => 1 | _, _ => 0
  | 31 => match a.val, b.val with | 1, 3 => 3 | 1, 4 => 1 | 1, 5 => 1 | 1, 6 => 1 | 3, 4 => 3 | 3, 5 => 3 | 3, 6 => 3 | 4, 5 => 1 | 4, 6 => 1 | 5, 6 => 1 | _, _ => 0
  | 32 => match a.val, b.val with | 2, 3 => 1 | 2, 4 => 3 | 2, 5 => 1 | 2, 6 => 1 | 3, 4 => 3 | 3, 5 => 1 | 3, 6 => 1 | 4, 5 => 3 | 4, 6 => 3 | 5, 6 => 1 | _, _ => 0
  | 33 => match a.val, b.val with | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 1 | 0, 5 => 7 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 1 | 1, 5 => 7 | 2, 3 => 1 | 2, 4 => 1 | 2, 5 => 7 | 3, 4 => 1 | 3, 5 => 7 | 4, 5 => 7 | _, _ => 0
  | 34 => match a.val, b.val with | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 1 | 0, 6 => 7 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 1 | 1, 6 => 7 | 2, 3 => 1 | 2, 4 => 1 | 2, 6 => 7 | 3, 4 => 1 | 3, 6 => 7 | 4, 6 => 7 | _, _ => 0
  | 35 => match a.val, b.val with | 0, 1 => 1 | 0, 2 => 7 | 0, 4 => 1 | 0, 5 => 1 | 0, 6 => 1 | 1, 2 => 7 | 1, 4 => 1 | 1, 5 => 1 | 1, 6 => 1 | 2, 4 => 7 | 2, 5 => 7 | 2, 6 => 7 | 4, 5 => 1 | 4, 6 => 1 | 5, 6 => 1 | _, _ => 0
  | 36 => match a.val, b.val with | 0, 1 => 1 | 0, 3 => 7 | 0, 4 => 1 | 0, 5 => 1 | 0, 6 => 1 | 1, 3 => 7 | 1, 4 => 1 | 1, 5 => 1 | 1, 6 => 1 | 3, 4 => 7 | 3, 5 => 7 | 3, 6 => 7 | 4, 5 => 1 | 4, 6 => 1 | 5, 6 => 1 | _, _ => 0
  | 37 => match a.val, b.val with | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 1 | 0, 5 => 7 | 0, 6 => 1 | 2, 3 => 1 | 2, 4 => 1 | 2, 5 => 7 | 2, 6 => 1 | 3, 4 => 1 | 3, 5 => 7 | 3, 6 => 1 | 4, 5 => 7 | 4, 6 => 1 | 5, 6 => 7 | _, _ => 0
  | 38 => match a.val, b.val with | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 1 | 1, 5 => 7 | 1, 6 => 1 | 2, 3 => 1 | 2, 4 => 1 | 2, 5 => 7 | 2, 6 => 1 | 3, 4 => 1 | 3, 5 => 7 | 3, 6 => 1 | 4, 5 => 7 | 4, 6 => 1 | 5, 6 => 7 | _, _ => 0
  | 39 => match a.val, b.val with | 0, 1 => 3 | 0, 2 => 3 | 0, 3 => 3 | 0, 5 => 3 | 0, 6 => 3 | 1, 2 => 3 | 1, 3 => 3 | 1, 5 => 3 | 1, 6 => 3 | 2, 3 => 3 | 2, 5 => 3 | 2, 6 => 3 | 3, 5 => 3 | 3, 6 => 3 | 5, 6 => 3 | _, _ => 0
  | _ => match a.val, b.val with | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 15 | 0, 5 => 1 | 0, 6 => 1 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 15 | 1, 5 => 1 | 1, 6 => 1 | 2, 3 => 1 | 2, 4 => 15 | 2, 5 => 1 | 2, 6 => 1 | 3, 4 => 15 | 3, 5 => 1 | 3, 6 => 1 | 4, 5 => 15 | 4, 6 => 15 | 5, 6 => 1 | _, _ => 0

/-- Auxiliary definition `baseG1Mat42` in `BaseG1`. -/
def baseG1Mat42 (i j : Fin 42) : Int :=
  match i.val with
  | 0 => match j.val with | 0 => (-1) | _ => 0
  | 1 => match j.val with | 7 => (-1) | _ => 0
  | 2 => match j.val with | 8 => (-1) | _ => 0
  | 3 => match j.val with | 12 => (-1) | _ => 0
  | 4 => match j.val with | 13 => (-1) | _ => 0
  | 5 => match j.val with | 15 => (-1) | _ => 0
  | 6 => match j.val with | 16 => (-1) | _ => 0
  | 7 => match j.val with | 18 => (-1) | _ => 0
  | 8 => match j.val with | 22 => (-1) | _ => 0
  | 9 => match j.val with | 23 => (-1) | _ => 0
  | 10 => match j.val with | 25 => (-1) | _ => 0
  | 11 => match j.val with | 26 => (-1) | _ => 0
  | 12 => match j.val with | 28 => (-1) | _ => 0
  | 13 => match j.val with | 31 => (-1) | _ => 0
  | 14 => match j.val with | 33 => (-1) | _ => 0
  | 15 => match j.val with | 34 => (-1) | _ => 0
  | 16 => match j.val with | 0 => (-1) | 3 => (-1) | 6 => 1 | 12 => (-1) | 22 => (-1) | _ => 0
  | 17 => match j.val with | 1 => (-1) | 2 => 1 | 7 => (-1) | 13 => (-1) | 23 => (-1) | _ => 0
  | 18 => match j.val with | 2 => (-1) | 3 => (-1) | 9 => 1 | 15 => (-1) | 25 => (-1) | _ => 0
  | 19 => match j.val with | 4 => (-1) | 5 => 1 | 7 => (-1) | 16 => (-1) | 26 => (-1) | _ => 0
  | 20 => match j.val with | 5 => (-1) | 6 => (-1) | 9 => 1 | 18 => (-1) | 28 => (-1) | _ => 0
  | 21 => match j.val with | 7 => (-1) | 8 => (-1) | 9 => 1 | 19 => (-1) | 29 => (-1) | _ => 0
  | 22 => match j.val with | 10 => 1 | 11 => (-1) | 13 => (-1) | 16 => (-1) | 30 => (-1) | _ => 0
  | 23 => match j.val with | 10 => 1 | 12 => (-1) | 14 => (-1) | 17 => (-1) | 31 => (-1) | _ => 0
  | 24 => match j.val with | 11 => (-1) | 12 => (-1) | 15 => (-1) | 18 => (-1) | 32 => 1 | _ => 0
  | 25 => match j.val with | 13 => (-1) | 14 => (-1) | 15 => (-1) | 19 => 1 | 33 => (-1) | _ => 0
  | 26 => match j.val with | 16 => (-1) | 17 => (-1) | 18 => (-1) | 19 => 1 | 34 => (-1) | _ => 0
  | 27 => match j.val with | 20 => 1 | 21 => (-1) | 23 => (-1) | 26 => (-1) | 30 => (-1) | _ => 0
  | 28 => match j.val with | 20 => 1 | 22 => (-1) | 24 => (-1) | 27 => (-1) | 31 => (-1) | _ => 0
  | 29 => match j.val with | 21 => (-1) | 22 => (-1) | 25 => (-1) | 28 => (-1) | 32 => 1 | _ => 0
  | 30 => match j.val with | 23 => (-1) | 24 => (-1) | 25 => (-1) | 29 => 1 | 33 => (-1) | _ => 0
  | 31 => match j.val with | 26 => (-1) | 27 => (-1) | 28 => (-1) | 29 => 1 | 34 => (-1) | _ => 0
  | 32 => match j.val with | 30 => (-1) | 31 => (-1) | 32 => 1 | 33 => (-1) | 34 => (-1) | _ => 0
  | 33 => match j.val with | 0 => 1 | 1 => 1 | 2 => (-1) | 4 => 1 | 5 => (-1) | 7 => (-1) | 10 => 1 | 11 => (-1) | 13 => (-1) | 16 => (-1) | 20 => 1 | 21 => (-1) | 23 => (-1) | 26 => (-1) | 30 => (-1) | 35 => (-1) | _ => 0
  | 34 => match j.val with | 0 => 1 | 1 => 1 | 3 => (-1) | 4 => 1 | 6 => (-1) | 8 => (-1) | 10 => 1 | 12 => (-1) | 14 => (-1) | 17 => (-1) | 20 => 1 | 22 => (-1) | 24 => (-1) | 27 => (-1) | 31 => (-1) | 36 => (-1) | _ => 0
  | 35 => match j.val with | 1 => (-1) | 2 => (-1) | 3 => (-1) | 7 => 1 | 8 => 1 | 9 => 1 | 13 => (-1) | 14 => (-1) | 15 => (-1) | 19 => 1 | 23 => (-1) | 24 => (-1) | 25 => (-1) | 29 => 1 | 33 => (-1) | 38 => (-1) | _ => 0
  | 36 => match j.val with | 4 => (-1) | 5 => (-1) | 6 => (-1) | 7 => 1 | 8 => 1 | 9 => 1 | 16 => (-1) | 17 => (-1) | 18 => (-1) | 19 => 1 | 26 => (-1) | 27 => (-1) | 28 => (-1) | 29 => 1 | 34 => (-1) | 39 => (-1) | _ => 0
  | 37 => match j.val with | 10 => 1 | 11 => (-1) | 12 => 1 | 13 => (-1) | 14 => 1 | 15 => (-1) | 16 => (-1) | 17 => 1 | 18 => (-1) | 19 => (-1) | 30 => (-1) | 31 => 1 | 32 => (-1) | 33 => (-1) | 34 => (-1) | 40 => (-1) | _ => 0
  | 38 => match j.val with | 20 => 1 | 21 => (-1) | 22 => 1 | 23 => (-1) | 24 => 1 | 25 => (-1) | 26 => (-1) | 27 => 1 | 28 => (-1) | 29 => (-1) | 30 => (-1) | 31 => 1 | 32 => (-1) | 33 => (-1) | 34 => (-1) | 41 => (-1) | _ => 0
  | 39 => match j.val with | 0 => (-1) | 2 => (-1) | 3 => (-1) | 5 => (-1) | 6 => (-1) | 9 => (-1) | 11 => (-1) | 12 => (-1) | 15 => (-1) | 18 => (-1) | 21 => (-1) | 22 => (-1) | 25 => (-1) | 28 => (-1) | 32 => (-1) | 37 => 3 | _ => 0
  | 40 => match j.val with | 0 => 1 | 1 => (-1) | 2 => 1 | 3 => 1 | 4 => (-1) | 5 => 1 | 6 => 1 | 7 => (-1) | 8 => (-1) | 9 => 1 | 10 => (-1) | 11 => 1 | 12 => 1 | 13 => (-1) | 14 => (-1) | 15 => 1 | 16 => (-1) | 17 => (-1) | 18 => 1 | 19 => (-1) | 20 => (-1) | 21 => 1 | 22 => 1 | 23 => (-1) | 24 => (-1) | 25 => 1 | 26 => (-1) | 27 => (-1) | 28 => 1 | 29 => (-1) | 30 => (-1) | 31 => (-1) | 32 => 1 | 33 => (-1) | 34 => (-1) | 35 => (-1) | 36 => (-1) | 37 => 1 | 38 => (-1) | 39 => (-1) | 40 => (-1) | 41 => (-1) | _ => 0
  | _ => match j.val with | 1 => 1 | _ => 0

/-- Auxiliary definition `baseG1Inv42` in `BaseG1`. -/
def baseG1Inv42 (r i : Fin 42) : Int :=
  match r.val with
  | 0 => match i.val with | 0 => (-12) | _ => 0
  | 1 => match i.val with | 41 => 12 | _ => 0
  | 2 => match i.val with | 1 => (-12) | 4 => (-12) | 9 => (-12) | 17 => 12 | 41 => 12 | _ => 0
  | 3 => match i.val with | 0 => 8 | 1 => 24 | 2 => 12 | 3 => 12 | 5 => 4 | 6 => 12 | 7 => 16 | 8 => 12 | 10 => 4 | 11 => 12 | 12 => 16 | 14 => 48 | 15 => 48 | 16 => (-12) | 18 => 20 | 19 => (-12) | 20 => 8 | 21 => (-24) | 22 => 18 | 23 => 6 | 24 => 2 | 25 => (-6) | 26 => (-6) | 27 => 18 | 28 => 6 | 29 => 2 | 30 => (-6) | 31 => (-6) | 32 => (-24) | 33 => (-6) | 34 => (-6) | 35 => (-6) | 36 => (-6) | 37 => (-6) | 38 => (-6) | 39 => (-2) | 40 => 6 | 41 => 12 | _ => 0
  | 4 => match i.val with | 0 => 12 | 3 => 12 | 4 => (-12) | 5 => (-12) | 6 => 12 | 7 => 12 | 8 => 12 | 9 => (-12) | 10 => (-12) | 11 => 12 | 12 => 12 | 16 => (-12) | 17 => 12 | 18 => 12 | 19 => (-12) | 20 => (-12) | 41 => 12 | _ => 0
  | 5 => match i.val with | 0 => 12 | 1 => (-12) | 3 => 12 | 4 => (-12) | 5 => (-12) | 7 => 12 | 8 => 12 | 9 => (-12) | 10 => (-12) | 12 => 12 | 16 => (-12) | 17 => 12 | 18 => 12 | 20 => (-12) | 41 => 12 | _ => 0
  | 6 => match i.val with | 0 => (-4) | 1 => 24 | 2 => 12 | 5 => 4 | 6 => 12 | 7 => 16 | 10 => 4 | 11 => 12 | 12 => 16 | 14 => 48 | 15 => 48 | 18 => 20 | 19 => (-12) | 20 => 8 | 21 => (-24) | 22 => 18 | 23 => 6 | 24 => 2 | 25 => (-6) | 26 => (-6) | 27 => 18 | 28 => 6 | 29 => 2 | 30 => (-6) | 31 => (-6) | 32 => (-24) | 33 => (-6) | 34 => (-6) | 35 => (-6) | 36 => (-6) | 37 => (-6) | 38 => (-6) | 39 => (-2) | 40 => 6 | 41 => 12 | _ => 0
  | 7 => match i.val with | 1 => (-12) | _ => 0
  | 8 => match i.val with | 2 => (-12) | _ => 0
  | 9 => match i.val with | 0 => 8 | 1 => 12 | 2 => 12 | 3 => 12 | 4 => (-12) | 5 => (-8) | 6 => 12 | 7 => 16 | 8 => 12 | 9 => (-12) | 10 => (-8) | 11 => 12 | 12 => 16 | 14 => 48 | 15 => 48 | 16 => (-12) | 17 => 12 | 18 => 32 | 19 => (-12) | 20 => 8 | 21 => (-24) | 22 => 18 | 23 => 6 | 24 => 2 | 25 => (-6) | 26 => (-6) | 27 => 18 | 28 => 6 | 29 => 2 | 30 => (-6) | 31 => (-6) | 32 => (-24) | 33 => (-6) | 34 => (-6) | 35 => (-6) | 36 => (-6) | 37 => (-6) | 38 => (-6) | 39 => (-2) | 40 => 6 | 41 => 24 | _ => 0
  | 10 => match i.val with | 0 => 8 | 1 => 24 | 2 => 24 | 3 => 12 | 4 => (-12) | 5 => 4 | 6 => 12 | 7 => 28 | 10 => (-8) | 11 => 24 | 12 => 16 | 13 => (-12) | 14 => 60 | 15 => 60 | 16 => (-12) | 17 => 12 | 18 => 32 | 19 => (-12) | 20 => 8 | 21 => (-36) | 22 => 24 | 23 => 12 | 24 => (-4) | 25 => (-12) | 26 => (-12) | 27 => 12 | 28 => 12 | 29 => 8 | 30 => (-12) | 31 => (-12) | 32 => (-24) | 33 => (-6) | 34 => (-6) | 35 => (-6) | 36 => (-6) | 37 => (-6) | 38 => (-6) | 39 => (-2) | 40 => 6 | 41 => 24 | _ => 0
  | 11 => match i.val with | 0 => 4 | 1 => 12 | 2 => 12 | 3 => 12 | 5 => 8 | 6 => 12 | 7 => 20 | 10 => (-4) | 11 => 12 | 12 => 8 | 13 => (-12) | 14 => 24 | 15 => 24 | 16 => (-6) | 17 => 6 | 18 => 16 | 19 => (-6) | 20 => 4 | 21 => (-18) | 22 => 6 | 23 => 6 | 24 => (-8) | 25 => (-6) | 26 => (-6) | 27 => 6 | 28 => 6 | 29 => 4 | 30 => (-6) | 31 => (-6) | 32 => (-6) | 33 => (-3) | 34 => (-3) | 35 => (-3) | 36 => (-3) | 37 => (-3) | 38 => (-3) | 39 => (-1) | 40 => 3 | 41 => 12 | _ => 0
  | 12 => match i.val with | 3 => (-12) | _ => 0
  | 13 => match i.val with | 4 => (-12) | _ => 0
  | 14 => match i.val with | 0 => 4 | 1 => 12 | 2 => 12 | 3 => 12 | 5 => 8 | 7 => 8 | 10 => (-4) | 11 => 12 | 12 => 8 | 14 => 36 | 15 => 24 | 16 => (-6) | 17 => 6 | 18 => 16 | 19 => (-6) | 20 => 4 | 21 => (-18) | 22 => 12 | 24 => (-2) | 25 => (-12) | 27 => 6 | 28 => 6 | 29 => 4 | 30 => (-6) | 31 => (-6) | 32 => (-12) | 33 => (-3) | 34 => (-3) | 35 => (-3) | 36 => (-3) | 37 => (-3) | 38 => (-3) | 39 => (-1) | 40 => 3 | 41 => 12 | _ => 0
  | 15 => match i.val with | 5 => (-12) | _ => 0
  | 16 => match i.val with | 6 => (-12) | _ => 0
  | 17 => match i.val with | 0 => 4 | 1 => 12 | 2 => 12 | 3 => 12 | 4 => (-12) | 5 => (-4) | 6 => 12 | 7 => 20 | 10 => (-4) | 11 => 12 | 12 => 8 | 14 => 24 | 15 => 36 | 16 => (-6) | 17 => 6 | 18 => 16 | 19 => (-6) | 20 => 4 | 21 => (-18) | 22 => 12 | 24 => (-2) | 26 => (-12) | 27 => 6 | 28 => 6 | 29 => 4 | 30 => (-6) | 31 => (-6) | 32 => (-12) | 33 => (-3) | 34 => (-3) | 35 => (-3) | 36 => (-3) | 37 => (-3) | 38 => (-3) | 39 => (-1) | 40 => 3 | 41 => 12 | _ => 0
  | 18 => match i.val with | 7 => (-12) | _ => 0
  | 19 => match i.val with | 0 => 4 | 1 => 12 | 2 => 12 | 3 => 12 | 4 => (-12) | 5 => (-4) | 7 => 8 | 10 => (-4) | 11 => 12 | 12 => 8 | 14 => 24 | 15 => 24 | 16 => (-6) | 17 => 6 | 18 => 16 | 19 => (-6) | 20 => 4 | 21 => (-18) | 22 => 12 | 24 => (-2) | 27 => 6 | 28 => 6 | 29 => 4 | 30 => (-6) | 31 => (-6) | 32 => (-12) | 33 => (-3) | 34 => (-3) | 35 => (-3) | 36 => (-3) | 37 => (-3) | 38 => (-3) | 39 => (-1) | 40 => 3 | 41 => 12 | _ => 0
  | 20 => match i.val with | 0 => 8 | 1 => 24 | 2 => 24 | 5 => (-8) | 6 => 24 | 7 => 16 | 8 => 12 | 9 => (-12) | 10 => 4 | 11 => 12 | 12 => 28 | 13 => (-12) | 14 => 60 | 15 => 60 | 16 => (-12) | 17 => 12 | 18 => 32 | 19 => (-12) | 20 => 8 | 21 => (-36) | 22 => 12 | 23 => 12 | 24 => 8 | 25 => (-12) | 26 => (-12) | 27 => 24 | 28 => 12 | 29 => (-4) | 30 => (-12) | 31 => (-12) | 32 => (-24) | 33 => (-6) | 34 => (-6) | 35 => (-6) | 36 => (-6) | 37 => (-6) | 38 => (-6) | 39 => (-2) | 40 => 6 | 41 => 24 | _ => 0
  | 21 => match i.val with | 0 => 4 | 1 => 12 | 2 => 12 | 5 => (-4) | 6 => 12 | 7 => 8 | 8 => 12 | 10 => 8 | 11 => 12 | 12 => 20 | 13 => (-12) | 14 => 24 | 15 => 24 | 16 => (-6) | 17 => 6 | 18 => 16 | 19 => (-6) | 20 => 4 | 21 => (-18) | 22 => 6 | 23 => 6 | 24 => 4 | 25 => (-6) | 26 => (-6) | 27 => 6 | 28 => 6 | 29 => (-8) | 30 => (-6) | 31 => (-6) | 32 => (-6) | 33 => (-3) | 34 => (-3) | 35 => (-3) | 36 => (-3) | 37 => (-3) | 38 => (-3) | 39 => (-1) | 40 => 3 | 41 => 12 | _ => 0
  | 22 => match i.val with | 8 => (-12) | _ => 0
  | 23 => match i.val with | 9 => (-12) | _ => 0
  | 24 => match i.val with | 0 => 4 | 1 => 12 | 2 => 12 | 5 => (-4) | 6 => 12 | 7 => 8 | 8 => 12 | 10 => 8 | 12 => 8 | 14 => 36 | 15 => 24 | 16 => (-6) | 17 => 6 | 18 => 16 | 19 => (-6) | 20 => 4 | 21 => (-18) | 22 => 6 | 23 => 6 | 24 => 4 | 25 => (-6) | 26 => (-6) | 27 => 12 | 29 => (-2) | 30 => (-12) | 32 => (-12) | 33 => (-3) | 34 => (-3) | 35 => (-3) | 36 => (-3) | 37 => (-3) | 38 => (-3) | 39 => (-1) | 40 => 3 | 41 => 12 | _ => 0
  | 25 => match i.val with | 10 => (-12) | _ => 0
  | 26 => match i.val with | 11 => (-12) | _ => 0
  | 27 => match i.val with | 0 => 4 | 1 => 12 | 2 => 12 | 5 => (-4) | 6 => 12 | 7 => 8 | 8 => 12 | 9 => (-12) | 10 => (-4) | 11 => 12 | 12 => 20 | 14 => 24 | 15 => 36 | 16 => (-6) | 17 => 6 | 18 => 16 | 19 => (-6) | 20 => 4 | 21 => (-18) | 22 => 6 | 23 => 6 | 24 => 4 | 25 => (-6) | 26 => (-6) | 27 => 12 | 29 => (-2) | 31 => (-12) | 32 => (-12) | 33 => (-3) | 34 => (-3) | 35 => (-3) | 36 => (-3) | 37 => (-3) | 38 => (-3) | 39 => (-1) | 40 => 3 | 41 => 12 | _ => 0
  | 28 => match i.val with | 12 => (-12) | _ => 0
  | 29 => match i.val with | 0 => 4 | 1 => 12 | 2 => 12 | 5 => (-4) | 6 => 12 | 7 => 8 | 8 => 12 | 9 => (-12) | 10 => (-4) | 12 => 8 | 14 => 24 | 15 => 24 | 16 => (-6) | 17 => 6 | 18 => 16 | 19 => (-6) | 20 => 4 | 21 => (-18) | 22 => 6 | 23 => 6 | 24 => 4 | 25 => (-6) | 26 => (-6) | 27 => 12 | 29 => (-2) | 32 => (-12) | 33 => (-3) | 34 => (-3) | 35 => (-3) | 36 => (-3) | 37 => (-3) | 38 => (-3) | 39 => (-1) | 40 => 3 | 41 => 12 | _ => 0
  | 30 => match i.val with | 0 => 4 | 1 => 12 | 2 => 12 | 5 => (-4) | 6 => 12 | 7 => 8 | 10 => (-4) | 11 => 12 | 12 => 8 | 14 => 36 | 15 => 36 | 16 => (-6) | 17 => 6 | 18 => 16 | 19 => (-6) | 20 => 4 | 21 => (-18) | 22 => 6 | 23 => 6 | 24 => 4 | 25 => (-6) | 26 => (-6) | 27 => 6 | 28 => 6 | 29 => 4 | 30 => (-6) | 31 => (-6) | 32 => (-18) | 33 => (-3) | 34 => (-3) | 35 => (-3) | 36 => (-3) | 37 => (-3) | 38 => (-3) | 39 => (-1) | 40 => 3 | 41 => 12 | _ => 0
  | 31 => match i.val with | 13 => (-12) | _ => 0
  | 32 => match i.val with | 0 => 4 | 1 => 12 | 2 => 12 | 5 => (-4) | 6 => 12 | 7 => 8 | 10 => (-4) | 11 => 12 | 12 => 8 | 13 => (-12) | 14 => 24 | 15 => 24 | 16 => (-6) | 17 => 6 | 18 => 16 | 19 => (-6) | 20 => 4 | 21 => (-18) | 22 => 6 | 23 => 6 | 24 => 4 | 25 => (-6) | 26 => (-6) | 27 => 6 | 28 => 6 | 29 => 4 | 30 => (-6) | 31 => (-6) | 32 => (-6) | 33 => (-3) | 34 => (-3) | 35 => (-3) | 36 => (-3) | 37 => (-3) | 38 => (-3) | 39 => (-1) | 40 => 3 | 41 => 12 | _ => 0
  | 33 => match i.val with | 14 => (-12) | _ => 0
  | 34 => match i.val with | 15 => (-12) | _ => 0
  | 35 => match i.val with | 0 => (-8) | 1 => 48 | 2 => 12 | 4 => 12 | 5 => (-4) | 6 => 24 | 7 => 8 | 9 => 12 | 10 => (-4) | 11 => 24 | 12 => 8 | 14 => 36 | 15 => 36 | 16 => (-6) | 17 => (-6) | 18 => 16 | 19 => (-18) | 20 => 4 | 21 => (-18) | 22 => 18 | 23 => 6 | 24 => 4 | 25 => (-6) | 26 => (-6) | 27 => 18 | 28 => 6 | 29 => 4 | 30 => (-6) | 31 => (-6) | 32 => (-18) | 33 => (-15) | 34 => (-3) | 35 => (-3) | 36 => (-3) | 37 => (-3) | 38 => (-3) | 39 => (-1) | 40 => 3 | 41 => 12 | _ => 0
  | 36 => match i.val with | 0 => (-4) | 1 => (-48) | 2 => (-12) | 4 => (-12) | 5 => (-20) | 6 => (-12) | 7 => (-20) | 9 => (-12) | 10 => (-20) | 11 => (-12) | 12 => (-20) | 13 => (-12) | 14 => (-96) | 15 => (-96) | 17 => 12 | 18 => (-28) | 19 => 12 | 20 => (-28) | 21 => 48 | 22 => (-36) | 24 => (-4) | 25 => 12 | 26 => 12 | 27 => (-36) | 29 => (-4) | 30 => 12 | 31 => 12 | 32 => 48 | 33 => 12 | 35 => 12 | 36 => 12 | 37 => 12 | 38 => 12 | 39 => 4 | 40 => (-12) | _ => 0
  | 37 => match i.val with | 0 => 8 | 1 => 24 | 2 => 24 | 3 => 12 | 4 => (-12) | 5 => (-8) | 6 => 24 | 7 => 28 | 8 => 12 | 9 => (-12) | 10 => (-8) | 11 => 24 | 12 => 28 | 13 => (-12) | 14 => 72 | 15 => 72 | 16 => (-18) | 17 => 18 | 18 => 44 | 19 => (-18) | 20 => 8 | 21 => (-42) | 22 => 24 | 23 => 12 | 24 => 2 | 25 => (-12) | 26 => (-12) | 27 => 24 | 28 => 12 | 29 => 2 | 30 => (-12) | 31 => (-12) | 32 => (-30) | 33 => (-9) | 34 => (-9) | 35 => (-9) | 36 => (-9) | 37 => (-9) | 38 => (-9) | 39 => 1 | 40 => 9 | 41 => 36 | _ => 0
  | 38 => match i.val with | 1 => (-12) | 2 => (-12) | 5 => (-12) | 10 => (-12) | 14 => (-12) | 18 => 12 | 25 => 12 | 30 => 12 | 35 => (-12) | 41 => (-12) | _ => 0
  | 39 => match i.val with | 0 => (-12) | 1 => (-12) | 2 => (-12) | 3 => (-12) | 4 => 12 | 5 => 12 | 6 => (-12) | 7 => (-24) | 8 => (-12) | 9 => 12 | 10 => 12 | 11 => (-12) | 12 => (-24) | 15 => (-12) | 16 => 12 | 17 => (-12) | 18 => (-12) | 19 => 12 | 20 => 24 | 26 => 12 | 31 => 12 | 36 => (-12) | 41 => (-12) | _ => 0
  | 40 => match i.val with | 5 => 24 | 7 => 24 | 14 => 24 | 15 => 24 | 22 => 18 | 23 => (-6) | 24 => (-6) | 25 => (-6) | 26 => (-6) | 32 => (-6) | 37 => (-12) | _ => 0
  | _ => match i.val with | 10 => 24 | 12 => 24 | 14 => 24 | 15 => 24 | 27 => 18 | 28 => (-6) | 29 => (-6) | 30 => (-6) | 31 => (-6) | 32 => (-6) | 38 => (-12) | _ => 0

/-- Depth-`d` binary-splitting universal checker over `[lo, lo + 2^d)`.
    Keeps kernel reduction stack depth `O(log N)` with zero `maxRecDepth` inflation. -/
def allPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, f => f lo
  | d + 1, lo, f => allPow2 d lo f && allPow2 d (lo + 2 ^ d) f

theorem allPow2_eq_true_iff (d lo : Nat) (f : Nat → Bool) :
    allPow2 d lo f = true ↔ ∀ i : Nat, lo ≤ i → i < lo + 2 ^ d → f i = true := by
  induction d generalizing lo with
  | zero =>
    simp only [allPow2, Nat.pow_zero]
    constructor
    · intro h i h1 h2; have : i = lo := by omega
      subst this; exact h
    · intro h; exact h lo (Nat.le_refl _) (by omega)
  | succ d ih =>
    simp only [allPow2, Bool.and_eq_true, ih]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
      rw [Nat.pow_succ]; omega
    constructor
    · rintro ⟨hL, hR⟩ i h1 h2
      by_cases hmid : i < lo + 2 ^ d
      · exact hL i h1 hmid
      · exact hR i (by omega) (by omega)
    · intro h
      exact ⟨fun i h1 h2 => h i h1 (by omega), fun i h1 h2 => h i (by omega) (by omega)⟩

theorem allPow2_fin {n : Nat} (d : Nat) (hnd : n ≤ 2 ^ d) (f : Fin n → Bool)
    (hcheck : allPow2 d 0 (fun i => if h : i < n then f ⟨i, h⟩ else true) = true) :
    ∀ x : Fin n, f x = true := by
  intro x
  have h := (allPow2_eq_true_iff d 0 _).mp hcheck x.val (Nat.zero_le _) (by omega)
  simpa [x.isLt] using h

private def checkMat42Entry (r c : Fin 42) : Bool :=
  decide (sumFinW 42 (fun i => baseG1Inv42 r i * baseG1Mat42 i c) =
    if r == c then (12 : Int) else 0)

private theorem checkMat42_all :
    allPow2 6 0 (fun r => if hr : r < 42 then
      allPow2 6 0 (fun c => if hc : c < 42 then checkMat42Entry ⟨r, hr⟩ ⟨c, hc⟩ else true)
    else true) = true := by
  decide

/-- Exact integer left-inverse identity `baseG1Inv42 * baseG1Mat42 = 12 * I_42`. -/
theorem baseG1Inv42_mul_mat42 :
    ∀ r c : Fin 42,
      sumFinW 42 (fun i => baseG1Inv42 r i * baseG1Mat42 i c) =
        if r == c then (12 : Int) else 0 := by
  intro r c
  have hr := allPow2_fin 6 (by decide)
    (fun r' : Fin 42 => allPow2 6 0 (fun c' => if hc : c' < 42 then checkMat42Entry r' ⟨c', hc⟩ else true))
    checkMat42_all r
  have hc := allPow2_fin 6 (by decide) (fun c' : Fin 42 => checkMat42Entry r c') hr c
  exact of_decide_eq_true hc

private def checkBaseStarMask (i : Fin 41) (m : Fin 128) : Bool :=
  let b : Fin 7 → Bool := fun q => m.val.testBit q.val
  decide (baseG1StarScale i * Int.ofNat (starEntropy (baseG1StarWeight i) b) =
    slotPairsSum 7 (baseG1PairCoeff i) b +
    sumFinW 42 (fun j =>
      let c := baseG1Mat42 i.castSucc j
      if c == 0 then 0 else c * slotEvenParityInt (baseG1Pred42 j) b))

private theorem checkBaseStar_b0 :
    allPow2 3 0 (fun i => if hi : i < 41 then allPow2 7 0 (fun m => if hm : m < 128 then checkBaseStarMask ⟨i, hi⟩ ⟨m, hm⟩ else true) else true) = true := by decide
private theorem checkBaseStar_b1 :
    allPow2 3 8 (fun i => if hi : i < 41 then allPow2 7 0 (fun m => if hm : m < 128 then checkBaseStarMask ⟨i, hi⟩ ⟨m, hm⟩ else true) else true) = true := by decide
private theorem checkBaseStar_b2 :
    allPow2 3 16 (fun i => if hi : i < 41 then allPow2 7 0 (fun m => if hm : m < 128 then checkBaseStarMask ⟨i, hi⟩ ⟨m, hm⟩ else true) else true) = true := by decide
private theorem checkBaseStar_b3 :
    allPow2 3 24 (fun i => if hi : i < 41 then allPow2 7 0 (fun m => if hm : m < 128 then checkBaseStarMask ⟨i, hi⟩ ⟨m, hm⟩ else true) else true) = true := by decide
private theorem checkBaseStar_b4 :
    allPow2 2 32 (fun i => if hi : i < 41 then allPow2 7 0 (fun m => if hm : m < 128 then checkBaseStarMask ⟨i, hi⟩ ⟨m, hm⟩ else true) else true) = true := by decide
private theorem checkBaseStar_b5 :
    allPow2 2 36 (fun i => if hi : i < 41 then allPow2 7 0 (fun m => if hm : m < 128 then checkBaseStarMask ⟨i, hi⟩ ⟨m, hm⟩ else true) else true) = true := by decide
private theorem checkBaseStar_b6 :
    allPow2 1 40 (fun i => if hi : i < 41 then allPow2 7 0 (fun m => if hm : m < 128 then checkBaseStarMask ⟨i, hi⟩ ⟨m, hm⟩ else true) else true) = true := by decide

/-- Unified Walsh even-parity expansion for ALL 41 base `G_1` stars simultaneously! -/
theorem baseG1Star_evenParity_id :
    ∀ (i : Fin 41) (b0 b1 b2 b3 b4 b5 b6 : Bool),
      let b : Fin 7 → Bool := fun q =>
        if q.val == 0 then b0 else if q.val == 1 then b1 else if q.val == 2 then b2
        else if q.val == 3 then b3 else if q.val == 4 then b4 else if q.val == 5 then b5 else b6
      baseG1StarScale i * Int.ofNat (starEntropy (baseG1StarWeight i) b) =
        slotPairsSum 7 (baseG1PairCoeff i) b +
        sumFinW 42 (fun j => baseG1Mat42 i.castSucc j * slotEvenParityInt (baseG1Pred42 j) b) := by
  intro i b0 b1 b2 b3 b4 b5 b6
  dsimp only
  let b : Fin 7 → Bool := fun q =>
    if q.val == 0 then b0 else if q.val == 1 then b1 else if q.val == 2 then b2
    else if q.val == 3 then b3 else if q.val == 4 then b4 else if q.val == 5 then b5 else b6
  let mval : Nat :=
    (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
    (if b6 then 64 else 0)
  have hm : mval < 128 := by
    dsimp only [mval]; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide
  have hbeq : (fun q : Fin 7 => mval.testBit q.val) = b := by
    have hdec : ∀ (c0 c1 c2 c3 c4 c5 c6 : Bool) (q : Fin 7),
        (((if c0 then 1 else 0) + (if c1 then 2 else 0) + (if c2 then 4 else 0) +
          (if c3 then 8 else 0) + (if c4 then 16 else 0) + (if c5 then 32 else 0) +
          (if c6 then 64 else 0) : Nat)).testBit q.val =
        (if q.val == 0 then c0 else if q.val == 1 then c1 else if q.val == 2 then c2
         else if q.val == 3 then c3 else if q.val == 4 then c4 else if q.val == 5 then c5 else c6) := by
      decide
    funext q; exact hdec b0 b1 b2 b3 b4 b5 b6 q
  have hi : allPow2 7 0 (fun m' => if hm' : m' < 128 then checkBaseStarMask i ⟨m', hm'⟩ else true) = true := by
    by_cases h8 : i.val < 8
    · simpa [i.isLt] using (allPow2_eq_true_iff 3 0 _).mp checkBaseStar_b0 i.val (Nat.zero_le _) (by omega)
    · by_cases h16 : i.val < 16
      · simpa [i.isLt] using (allPow2_eq_true_iff 3 8 _).mp checkBaseStar_b1 i.val (by omega) (by omega)
      · by_cases h24 : i.val < 24
        · simpa [i.isLt] using (allPow2_eq_true_iff 3 16 _).mp checkBaseStar_b2 i.val (by omega) (by omega)
        · by_cases h32 : i.val < 32
          · simpa [i.isLt] using (allPow2_eq_true_iff 3 24 _).mp checkBaseStar_b3 i.val (by omega) (by omega)
          · by_cases h36 : i.val < 36
            · simpa [i.isLt] using (allPow2_eq_true_iff 2 32 _).mp checkBaseStar_b4 i.val (by omega) (by omega)
            · by_cases h40 : i.val < 40
              · simpa [i.isLt] using (allPow2_eq_true_iff 2 36 _).mp checkBaseStar_b5 i.val (by omega) (by omega)
              · simpa [i.isLt] using (allPow2_eq_true_iff 1 40 _).mp checkBaseStar_b6 i.val (by omega) (by have := i.isLt; omega)
  have hchk := of_decide_eq_true (allPow2_fin 7 (by decide) (fun m' : Fin 128 => checkBaseStarMask i m') hi ⟨mval, hm⟩)
  dsimp only [checkBaseStarMask] at hchk
  rw [hbeq] at hchk
  change baseG1StarScale i * Int.ofNat (starEntropy (baseG1StarWeight i) b) =
    slotPairsSum 7 (baseG1PairCoeff i) b +
    sumFinW 42 (fun j => baseG1Mat42 i.castSucc j * slotEvenParityInt (baseG1Pred42 j) b)
  rw [hchk]
  congr 1
  apply sumFinW_congr; intro j
  by_cases hc : baseG1Mat42 i.castSucc j = 0
  · simp [hc]
  · simp [beq_false_of_ne hc]

/-- Every 4- or 6-element subset of `Fin 7` equals `baseG1Pred42 j` for some `j : Fin 42`. -/
theorem exists_baseG1Pred42_of_card4_or_6 (M0 : Fin 7 → Bool)
    (hc : cardBool M0 = 4 ∨ cardBool M0 = 6) :
    ∃ j : Fin 42, baseG1Pred42 j = M0 := by
  have hdec : ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool),
      let M : Fin 7 → Bool := fun q =>
        if q.val == 0 then b0 else if q.val == 1 then b1 else if q.val == 2 then b2
        else if q.val == 3 then b3 else if q.val == 4 then b4 else if q.val == 5 then b5 else b6
      (cardBool M == 4 || cardBool M == 6) = true →
      (listOfFin 42 id).any (fun j => subsetEqBool (baseG1Pred42 j) M) = true := by
    decide
  let M' : Fin 7 → Bool := fun q =>
    if q.val == 0 then M0 ⟨0, by decide⟩ else if q.val == 1 then M0 ⟨1, by decide⟩
    else if q.val == 2 then M0 ⟨2, by decide⟩ else if q.val == 3 then M0 ⟨3, by decide⟩
    else if q.val == 4 then M0 ⟨4, by decide⟩ else if q.val == 5 then M0 ⟨5, by decide⟩
    else M0 ⟨6, by decide⟩
  have hMeq : M' = M0 := by
    funext ⟨qv, hqv⟩
    match qv with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl
    | m + 7 => omega
  have hcond : (cardBool M' == 4 || cardBool M' == 6) = true := by
    rw [hMeq]
    rcases hc with h4 | h6
    · simp [h4]
    · simp [h6]
  have hany := hdec (M0 ⟨0, by decide⟩) (M0 ⟨1, by decide⟩) (M0 ⟨2, by decide⟩)
    (M0 ⟨3, by decide⟩) (M0 ⟨4, by decide⟩) (M0 ⟨5, by decide⟩) (M0 ⟨6, by decide⟩) hcond
  rcases List.any_eq_true.mp hany with ⟨j, _, hsub⟩
  exact ⟨j, ((subsetEqBool_eq_true_iff _ _).mp hsub).trans hMeq⟩

/-! ## 4. Shared All-`k` Base-42 Vanishing Theorem -/

/-- Any integer functional `D` vanishing on Bell pairs, on the 41 lifted base `G_1` stars, and on
    the lifted anchor subset `baseG1AnchorIdx` vanishes on all 42 lifted base even subsets. -/
theorem evalPhys_base42_eq_zero_of_G1_sat (k : Nat)
    (D : (Fin (6 + k) → Bool) → Int)
    (hbell : ∀ u v : Fin (6 + k + 1), u ≠ v →
      evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
    (hbaseSat : ∀ i : Fin 41,
      evalPhys D (fun X => Int.ofNat (starEntropy (liftBaseWeight k (baseG1StarWeight i)) X)) = 0)
    (hanchor : evalPhys D (evenParityInt (liftBasePred k (baseG1Pred42 baseG1AnchorIdx))) = 0) :
    ∀ M0 : Fin 7 → Bool, (cardBool M0 = 4 ∨ cardBool M0 = 6) →
      evalPhys D (evenParityInt (liftBasePred k M0)) = 0 := by
  have evalPhys_add {N' : Nat} (D' : (Fin N' → Bool) → Int) (S1 S2 : (Fin (N' + 1) → Bool) → Int) :
      evalPhys D' (fun X => S1 X + S2 X) = evalPhys D' S1 + evalPhys D' S2 := by
    unfold evalPhys
    rw [sumBoolVec_congr (fun A => Int.mul_add (D' A) (S1 (extendPhys A)) (S2 (extendPhys A)))]
    exact sumBoolVec_add _ _
  have evalPhys_zero {N' : Nat} (D' : (Fin N' → Bool) → Int) :
      evalPhys D' (fun _ => 0) = 0 := by
    have hz (n : Nat) : sumBoolVec n (fun _ => 0) = 0 := by
      induction n with | zero => rfl | succ m ih => simp [sumBoolVec, ih]
    unfold evalPhys; rw [sumBoolVec_congr (fun _ => Int.mul_zero _)]; exact hz N'
  have evalPhys_sumFinW {N' m : Nat} (D' : (Fin N' → Bool) → Int)
      (F : Fin m → (Fin (N' + 1) → Bool) → Int) :
      evalPhys D' (fun X => sumFinW m (fun i => F i X)) =
        sumFinW m (fun i => evalPhys D' (F i)) := by
    induction m with
    | zero => exact evalPhys_zero D'
    | succ n ih => simp only [sumFinW]; rw [evalPhys_add, ih (fun i => F i.castSucc)]
  let x : Fin 42 → Int := fun j => evalPhys D (evenParityInt (liftBasePred k (baseG1Pred42 j)))
  have hinc7 : ∀ a b : Fin 7, a.val < b.val → (liftBaseParty k a).val < (liftBaseParty k b).val :=
    fun _ _ h => liftBaseParty_strictMono k h
  have hinj7 : ∀ a b : Fin 7, liftBaseParty k a = liftBaseParty k b → a = b :=
    inj_of_strictMono hinc7
  have hrow : ∀ i : Fin 42, sumFinW 42 (fun j => baseG1Mat42 i j * x j) = 0 := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · -- Row 41 is the unit anchor row `e_{baseG1AnchorIdx}`:
      have hterm : ∀ j : Fin 42, baseG1Mat42 (Fin.last 41) j * x j =
          if j == baseG1AnchorIdx then x baseG1AnchorIdx else 0 := by
        intro j
        by_cases hj : j = baseG1AnchorIdx
        · subst hj
          have h1 : baseG1Mat42 (Fin.last 41) baseG1AnchorIdx = 1 := by decide
          rw [h1]; simp
        · have h0 : baseG1Mat42 (Fin.last 41) j = 0 := by
            have hdec : ∀ j' : Fin 42, j' ≠ baseG1AnchorIdx → baseG1Mat42 (Fin.last 41) j' = 0 := by decide
            exact hdec j hj
          rw [h0]; simp [beq_false_of_ne hj]
      rw [sumFinW_congr 42 _ _ hterm]
      have hsum1 : ∀ (n : Nat) (u : Fin n) (val : Int),
          sumFinW n (fun j => if j == u then val else 0) = val := by
        intro n; induction n with
        | zero => intro u; exact Fin.elim0 u
        | succ m ih =>
          intro u val; simp only [sumFinW]
          refine Fin.lastCases ?_ ?_ u
          · have h0 : sumFinW m (fun j : Fin m => if j.castSucc == Fin.last m then val else 0) =
                sumFinW m (fun _ => (0 : Int)) := by
              apply sumFinW_congr; intro j
              have hne : j.castSucc ≠ Fin.last m := fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h)
              simp [beq_false_of_ne hne]
            rw [h0, sumFinW_zero]; simp
          · intro j0
            have hl : (Fin.last m == j0.castSucc) = false :=
              beq_false_of_ne (fun h => Nat.ne_of_lt j0.isLt (congrArg Fin.val h).symm)
            have hc : sumFinW m (fun j : Fin m => if j.castSucc == j0.castSucc then val else 0) =
                sumFinW m (fun j : Fin m => if j == j0 then val else 0) := by
              apply sumFinW_congr; intro j
              by_cases hjj : j = j0
              · subst hjj; simp
              · have hne : j.castSucc ≠ j0.castSucc := fun h => hjj (Fin.ext (by simpa using congrArg Fin.val h))
                simp [beq_false_of_ne hjj, beq_false_of_ne hne]
            rw [hl, hc, ih j0 val]; simp
      rw [hsum1 42 baseG1AnchorIdx (x baseG1AnchorIdx)]
      exact hanchor
    · -- Rows `0..40` come from the 41 saturating base `G_1` stars:
      intro i41
      have hpw : ∀ X : Fin (6 + k + 1) → Bool,
          baseG1StarScale i41 * Int.ofNat (starEntropy (liftBaseWeight k (baseG1StarWeight i41)) X) =
            slotPairsSum 7 (baseG1PairCoeff i41) (fun q => X (liftBaseParty k q)) +
            sumFinW 42 (fun j => baseG1Mat42 i41.castSucc j * evenParityInt (liftBasePred k (baseG1Pred42 j)) X) := by
        intro X
        rw [starEntropy_liftBaseWeight]
        let b : Fin 7 → Bool := fun q => X (liftBaseParty k q)
        have hbeq : (fun q : Fin 7 =>
            if q.val == 0 then b ⟨0, by decide⟩ else if q.val == 1 then b ⟨1, by decide⟩
            else if q.val == 2 then b ⟨2, by decide⟩ else if q.val == 3 then b ⟨3, by decide⟩
            else if q.val == 4 then b ⟨4, by decide⟩ else if q.val == 5 then b ⟨5, by decide⟩
            else b ⟨6, by decide⟩) = b := by
          funext ⟨qv, hqv⟩
          match qv with
          | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl
          | m + 7 => omega
        have hid := baseG1Star_evenParity_id i41 (b ⟨0, by decide⟩) (b ⟨1, by decide⟩) (b ⟨2, by decide⟩)
          (b ⟨3, by decide⟩) (b ⟨4, by decide⟩) (b ⟨5, by decide⟩) (b ⟨6, by decide⟩)
        dsimp only at hid
        rw [hbeq] at hid
        rw [hid]
        congr 1
        apply sumFinW_congr; intro j
        congr 1
        -- `slotEvenParityInt (baseG1Pred42 j) b = evenParityInt (liftBasePred k (baseG1Pred42 j)) X`
        have hmask_id : tupleMask (fun q : Fin 7 => q) (baseG1Pred42 j) = baseG1Pred42 j := by
          funext q; unfold tupleMask
          have hsum : sumFin 7 (fun i => if baseG1Pred42 j i && (i == q) then 1 else 0) =
              sumFin 7 (fun i => if i == q then (if baseG1Pred42 j i then 1 else 0) else 0) := by
            apply sumFin_congr; intro i; cases baseG1Pred42 j i <;> cases (i == q) <;> rfl
          rw [hsum, sumFin_ite_eq q]; cases baseG1Pred42 j q <;> rfl
        have htm : liftBasePred k (baseG1Pred42 j) = tupleMask (liftBaseParty k) (baseG1Pred42 j) := by
          have htm0 := tupleMask_liftBaseParty_eq_liftBasePred k (fun q : Fin 7 => q) (baseG1Pred42 j)
          rw [hmask_id] at htm0
          exact htm0.symm
        rw [htm]
        unfold slotEvenParityInt slotEvenParityNat evenParityInt evenParityNat
        rw [cardBool_tupleMask_and (liftBaseParty k) hinj7 (baseG1Pred42 j) X]
      have hev := congrArg (evalPhys D) (funext hpw)
      rw [evalPhys_smul, hbaseSat i41, Int.mul_zero, evalPhys_add,
          evalPhys_slotPairsSum_eq_zero D hbell (liftBaseParty k) hinc7 (baseG1PairCoeff i41),
          Int.zero_add, evalPhys_sumFinW] at hev
      rw [sumFinW_congr 42 (fun j => evalPhys D (fun X => baseG1Mat42 i41.castSucc j * evenParityInt (liftBasePred k (baseG1Pred42 j)) X))
            (fun j => baseG1Mat42 i41.castSucc j * x j) (fun j => evalPhys_smul D _ _)] at hev
      exact hev.symm
  -- Multiply on the left by `baseG1Inv42` to obtain `12 * x r = 0`, hence `x r = 0`!
  have hx0 : ∀ r : Fin 42, x r = 0 := by
    intro r
    have hmul_sum : ∀ (m : Nat) (c : Int) (f : Fin m → Int),
        c * sumFinW m f = sumFinW m (fun j => c * f j) := by
      intro m c f; induction m with
      | zero => simp [sumFinW]
      | succ n ih => simp only [sumFinW, Int.mul_add, ih (fun j => f j.castSucc)]
    have hmul_sum_r : ∀ (m : Nat) (f : Fin m → Int) (c : Int),
        sumFinW m f * c = sumFinW m (fun j => f j * c) := by
      intro m f c; induction m with
      | zero => simp [sumFinW]
      | succ n ih => simp only [sumFinW, Int.add_mul, ih (fun j => f j.castSucc)]
    have hswap : ∀ (m n : Nat) (F : Fin m → Fin n → Int),
        sumFinW m (fun i => sumFinW n (fun j => F i j)) =
          sumFinW n (fun j => sumFinW m (fun i => F i j)) := by
      intro m n F; induction m with
      | zero => simp only [sumFinW]; exact (sumFinW_zero n).symm
      | succ m' ih => simp only [sumFinW, ih (fun i => F i.castSucc), ← sumFinW_add]
    have hL0 : sumFinW 42 (fun i => baseG1Inv42 r i * sumFinW 42 (fun j => baseG1Mat42 i j * x j)) = 0 := by
      rw [sumFinW_congr 42 _ (fun _ => (0 : Int)) (fun i => by rw [hrow i, Int.mul_zero])]
      exact sumFinW_zero 42
    have hL1 : sumFinW 42 (fun i => baseG1Inv42 r i * sumFinW 42 (fun j => baseG1Mat42 i j * x j)) =
        sumFinW 42 (fun j => sumFinW 42 (fun i => baseG1Inv42 r i * baseG1Mat42 i j) * x j) := by
      rw [sumFinW_congr 42 _ (fun i => sumFinW 42 (fun j => baseG1Inv42 r i * (baseG1Mat42 i j * x j)))
            (fun i => hmul_sum 42 _ _), hswap]
      apply sumFinW_congr; intro j
      rw [hmul_sum_r 42]
      apply sumFinW_congr; intro i
      exact (Int.mul_assoc _ _ _).symm
    rw [hL1] at hL0
    rw [sumFinW_congr 42 _ (fun j => if r == j then (12 : Int) * x r else 0) (fun j => by
      rw [baseG1Inv42_mul_mat42 r j]
      by_cases hrj : r = j
      · subst hrj; simp
      · simp [beq_false_of_ne hrj])] at hL0
    have hsum1 : ∀ (n : Nat) (u : Fin n) (val : Int),
        sumFinW n (fun j => if u == j then val else 0) = val := by
      intro n; induction n with
      | zero => intro u; exact Fin.elim0 u
      | succ m ih =>
        intro u val; simp only [sumFinW]
        refine Fin.lastCases ?_ ?_ u
        · have h0 : sumFinW m (fun j : Fin m => if Fin.last m == j.castSucc then val else 0) =
              sumFinW m (fun _ => (0 : Int)) := by
            apply sumFinW_congr; intro j
            have hne : Fin.last m ≠ j.castSucc := fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h).symm
            simp [beq_false_of_ne hne]
          rw [h0, sumFinW_zero]; simp
        · intro j0
          have hl : (j0.castSucc == Fin.last m) = false :=
            beq_false_of_ne (fun h => Nat.ne_of_lt j0.isLt (congrArg Fin.val h))
          have hc : sumFinW m (fun j : Fin m => if j0.castSucc == j.castSucc then val else 0) =
              sumFinW m (fun j : Fin m => if j0 == j then val else 0) := by
            apply sumFinW_congr; intro j
            by_cases hjj : j0 = j
            · subst hjj; simp
            · have hne : j0.castSucc ≠ j.castSucc := fun h => hjj (Fin.ext (by simpa using congrArg Fin.val h))
              simp [beq_false_of_ne hjj, beq_false_of_ne hne]
          rw [hl, hc, ih j0 val]; simp
    rw [hsum1 42 r ((12 : Int) * x r)] at hL0
    omega
  intro M0 hc
  rcases exists_baseG1Pred42_of_card4_or_6 M0 hc with ⟨j, rfl⟩
  exact hx0 j

end HECK24

end

end Papers.hec_ladder_facets
