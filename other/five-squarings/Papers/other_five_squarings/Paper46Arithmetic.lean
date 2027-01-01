/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Papers.other_five_squarings.Paper46Scalar

namespace Papers.other_five_squarings

@[expose] public section

/-!
Integer certificates for the degree-33 witness. Each interval is checked
against the original outward-rounded recurrence before it is reused.
The integer data are explicit and the tests reduce in the kernel.
-/

namespace Paper46Arithmetic

open Paper46Bridge Paper46Scalar

private theorem eq_of_ends (u v : DyadicIV) (h : u.lo = v.lo ∧ u.hi = v.hi) : u = v := by
  cases u
  cases v
  exact congrArg₂ DyadicIV.mk h.1 h.2

private def accum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => accum f k + f k

private theorem accum_eq (f : ℕ → ℤ) (n : ℕ) :
    accum f n = ∑ j : Fin n, f j.val := by
  induction n with
  | zero => rw [accum, Fin.sum_univ_zero]
  | succ n ih =>
    rw [accum, ih]
    exact (Fin.sum_univ_castSucc (fun j : Fin (n + 1) => f j.val)).symm

private def sum33 (f : Fin 33 → ℤ) : ℤ := accum (fun i => f (Fin.ofNat 33 i)) 33

private theorem sum33_eq (f : Fin 33 → ℤ) : sum33 f = ∑ i, f i := by
  rw [sum33, accum_eq]
  simp only [Fin.ofNat_val_eq_self]

private def dot (w : Fin 33 → ℤ) (u : Fin 33 → DyadicIV) : DyadicIV :=
  ⟨sum33 (fun j => (DyadicIV.scaleInt (u j) (w j)).lo),
   sum33 (fun j => (DyadicIV.scaleInt (u j) (w j)).hi)⟩

private theorem dot_eq (w : Fin 33 → ℤ) (u : Fin 33 → DyadicIV) : dot w u = dotBox w u := by
  rw [dot, dotBox, sum33_eq, sum33_eq]

/-- Integer endpoints for the centre residual in the witness row order. -/
def residualValues : Fin 33 → DyadicIV :=
  ![⟨12351926, 12351983⟩,
    ⟨194604, 194823⟩,
    ⟨528229, 530838⟩,
    ⟨14702313, 14729203⟩,
    ⟨-21687501, -21357469⟩,
    ⟨-5876962, -2798574⟩,
    ⟨-16977240, 15655791⟩,
    ⟨-76386304, 95904353⟩,
    ⟨-614276945, 565657810⟩,
    ⟨-2447535042, 2399095314⟩,
    ⟨-8066842847, 8047010213⟩,
    ⟨-24631517471, 24655059788⟩,
    ⟨-56424868151, 56403877648⟩,
    ⟨-116717278508, 116764249858⟩,
    ⟨-195541371627, 195516334644⟩,
    ⟨-252904421612, 252935546976⟩,
    ⟨-33554432, -33554432⟩,
    ⟨3048042028, 3048042856⟩,
    ⟨-4030971959, -4030966895⟩,
    ⟨-3746472218, -3746400671⟩,
    ⟨-3523443713, -3522688898⟩,
    ⟨3389816723, 3399074647⟩,
    ⟨2797036398, 2881143154⟩,
    ⟨-3538232258, -2675476528⟩,
    ⟨86357769, 4524153355⟩,
    ⟨-17681296296, 11663491612⟩,
    ⟨-58536250304, 59532265876⟩,
    ⟨-198344246843, 185656135694⟩,
    ⟨-553344912897, 593171867962⟩,
    ⟨-1262365443639, 1319428699413⟩,
    ⟨-2609123198457, 2648353982719⟩,
    ⟨-4266970853914, 4393562577608⟩,
    ⟨-5352868187447, 5815282800637⟩]

private theorem value00 : residualBox D scaledCenter 0 = residualValues 0 := by
  apply eq_of_ends
  decide +kernel

private theorem value01 : residualBox D scaledCenter 1 = residualValues 1 := by
  apply eq_of_ends
  decide +kernel

private theorem value02 : residualBox D scaledCenter 2 = residualValues 2 := by
  apply eq_of_ends
  decide +kernel

private theorem value03 : residualBox D scaledCenter 3 = residualValues 3 := by
  apply eq_of_ends
  decide +kernel

private theorem value04 : residualBox D scaledCenter 4 = residualValues 4 := by
  apply eq_of_ends
  decide +kernel

private theorem value05 : residualBox D scaledCenter 5 = residualValues 5 := by
  apply eq_of_ends
  decide +kernel

private theorem value06 : residualBox D scaledCenter 6 = residualValues 6 := by
  apply eq_of_ends
  decide +kernel

private theorem value07 : residualBox D scaledCenter 7 = residualValues 7 := by
  apply eq_of_ends
  decide +kernel

private theorem value08 : residualBox D scaledCenter 8 = residualValues 8 := by
  apply eq_of_ends
  decide +kernel

private theorem value09 : residualBox D scaledCenter 9 = residualValues 9 := by
  apply eq_of_ends
  decide +kernel

private theorem value10 : residualBox D scaledCenter 10 = residualValues 10 := by
  apply eq_of_ends
  decide +kernel

private theorem value11 : residualBox D scaledCenter 11 = residualValues 11 := by
  apply eq_of_ends
  decide +kernel

private theorem value12 : residualBox D scaledCenter 12 = residualValues 12 := by
  apply eq_of_ends
  decide +kernel

private theorem value13 : residualBox D scaledCenter 13 = residualValues 13 := by
  apply eq_of_ends
  decide +kernel

private theorem value14 : residualBox D scaledCenter 14 = residualValues 14 := by
  apply eq_of_ends
  decide +kernel

private theorem value15 : residualBox D scaledCenter 15 = residualValues 15 := by
  apply eq_of_ends
  decide +kernel

private theorem value16 : residualBox D scaledCenter 16 = residualValues 16 := by
  apply eq_of_ends
  decide +kernel

private theorem value17 : residualBox D scaledCenter 17 = residualValues 17 := by
  apply eq_of_ends
  decide +kernel

private theorem value18 : residualBox D scaledCenter 18 = residualValues 18 := by
  apply eq_of_ends
  decide +kernel

private theorem value19 : residualBox D scaledCenter 19 = residualValues 19 := by
  apply eq_of_ends
  decide +kernel

private theorem value20 : residualBox D scaledCenter 20 = residualValues 20 := by
  apply eq_of_ends
  decide +kernel

private theorem value21 : residualBox D scaledCenter 21 = residualValues 21 := by
  apply eq_of_ends
  decide +kernel

private theorem value22 : residualBox D scaledCenter 22 = residualValues 22 := by
  apply eq_of_ends
  decide +kernel

private theorem value23 : residualBox D scaledCenter 23 = residualValues 23 := by
  apply eq_of_ends
  decide +kernel

private theorem value24 : residualBox D scaledCenter 24 = residualValues 24 := by
  apply eq_of_ends
  decide +kernel

private theorem value25 : residualBox D scaledCenter 25 = residualValues 25 := by
  apply eq_of_ends
  decide +kernel

private theorem value26 : residualBox D scaledCenter 26 = residualValues 26 := by
  apply eq_of_ends
  decide +kernel

private theorem value27 : residualBox D scaledCenter 27 = residualValues 27 := by
  apply eq_of_ends
  decide +kernel

private theorem value28 : residualBox D scaledCenter 28 = residualValues 28 := by
  apply eq_of_ends
  decide +kernel

private theorem value29 : residualBox D scaledCenter 29 = residualValues 29 := by
  apply eq_of_ends
  decide +kernel

private theorem value30 : residualBox D scaledCenter 30 = residualValues 30 := by
  apply eq_of_ends
  decide +kernel

private theorem value31 : residualBox D scaledCenter 31 = residualValues 31 := by
  apply eq_of_ends
  decide +kernel

private theorem value32 : residualBox D scaledCenter 32 = residualValues 32 := by
  apply eq_of_ends
  decide +kernel

/-- All 33 intervals agree with the original dyadic evaluation. -/
theorem residualValues_eq : residualBox D scaledCenter = residualValues := by
  funext i
  fin_cases i
  · exact value00
  · exact value01
  · exact value02
  · exact value03
  · exact value04
  · exact value05
  · exact value06
  · exact value07
  · exact value08
  · exact value09
  · exact value10
  · exact value11
  · exact value12
  · exact value13
  · exact value14
  · exact value15
  · exact value16
  · exact value17
  · exact value18
  · exact value19
  · exact value20
  · exact value21
  · exact value22
  · exact value23
  · exact value24
  · exact value25
  · exact value26
  · exact value27
  · exact value28
  · exact value29
  · exact value30
  · exact value31
  · exact value32

private theorem bound00 : magnitude (dot (inverseNum 0) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound01 : magnitude (dot (inverseNum 1) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound02 : magnitude (dot (inverseNum 2) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound03 : magnitude (dot (inverseNum 3) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound04 : magnitude (dot (inverseNum 4) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound05 : magnitude (dot (inverseNum 5) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound06 : magnitude (dot (inverseNum 6) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound07 : magnitude (dot (inverseNum 7) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound08 : magnitude (dot (inverseNum 8) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound09 : magnitude (dot (inverseNum 9) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound10 : magnitude (dot (inverseNum 10) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound11 : magnitude (dot (inverseNum 11) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound12 : magnitude (dot (inverseNum 12) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound13 : magnitude (dot (inverseNum 13) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound14 : magnitude (dot (inverseNum 14) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound15 : magnitude (dot (inverseNum 15) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound16 : magnitude (dot (inverseNum 16) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound17 : magnitude (dot (inverseNum 17) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound18 : magnitude (dot (inverseNum 18) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound19 : magnitude (dot (inverseNum 19) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound20 : magnitude (dot (inverseNum 20) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound21 : magnitude (dot (inverseNum 21) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound22 : magnitude (dot (inverseNum 22) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound23 : magnitude (dot (inverseNum 23) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound24 : magnitude (dot (inverseNum 24) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound25 : magnitude (dot (inverseNum 25) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound26 : magnitude (dot (inverseNum 26) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound27 : magnitude (dot (inverseNum 27) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound28 : magnitude (dot (inverseNum 28) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound29 : magnitude (dot (inverseNum 29) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound30 : magnitude (dot (inverseNum 30) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound31 : magnitude (dot (inverseNum 31) residualValues) ≤ etaNum := by
  decide +kernel

private theorem bound32 : magnitude (dot (inverseNum 32) residualValues) ≤ etaNum := by
  decide +kernel

/-- All preconditioned residuals obey the stated numerator bound. -/
theorem residual_tests (i : Fin 33) : residualTest i := by
  rw [residualTest, residualValues_eq, ← dot_eq]
  fin_cases i
  · exact bound00
  · exact bound01
  · exact bound02
  · exact bound03
  · exact bound04
  · exact bound05
  · exact bound06
  · exact bound07
  · exact bound08
  · exact bound09
  · exact bound10
  · exact bound11
  · exact bound12
  · exact bound13
  · exact bound14
  · exact bound15
  · exact bound16
  · exact bound17
  · exact bound18
  · exact bound19
  · exact bound20
  · exact bound21
  · exact bound22
  · exact bound23
  · exact bound24
  · exact bound25
  · exact bound26
  · exact bound27
  · exact bound28
  · exact bound29
  · exact bound30
  · exact bound31
  · exact bound32

end Paper46Arithmetic

end

end Papers.other_five_squarings
