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

public import Papers.hec_ladder_facets.Family3Ladder5

/-!
# Family3Ladder6

Part of the Lean 4 formalization of `other/hec-ladder-facets` (Hexagon `2612.05294v1`).
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

/-! ### Pure-Kernel `allPow2` Verification of Order-Free Table (3,456 Triples) and 16 Fallback Triples (505 Configs) -/

/-- Auxiliary definition `popMask7Of3` in `Family3Ladder6`. -/
def popMask7Of3 (bmask : Nat) : Nat := sumFin 7 (fun q => if bmask.testBit q.val then 1 else 0)

/-- Auxiliary definition `basePattern3` in `Family3Ladder6`. -/
def basePattern3 (idx : Fin 22) (r : Fin 10) : Bool :=
  if h : idx.val < 10 then baseRole3L ⟨idx.val, h⟩ r else baseRole3R ⟨idx.val - 10, by omega⟩ r

/-- Auxiliary definition `ofSlotPresent3` in `Family3Ladder6`. -/
def ofSlotPresent3 (bmask nA nB nC : Nat) (s : Fin 13) : Bool :=
  if s.val < 7 then bmask.testBit s.val
  else if s.val < 9 then decide (s.val - 7 < nA)
  else if s.val < 11 then decide (s.val - 9 < nB)
  else decide (s.val - 11 < nC)

/-- Auxiliary definition `ofSlotRole3` in `Family3Ladder6`. -/
def ofSlotRole3 (s : Fin 13) : Fin 10 :=
  if h : s.val < 6 then ⟨s.val, by omega⟩
  else if s.val == 6 then ⟨9, by decide⟩
  else if s.val < 9 then ⟨6, by decide⟩
  else if s.val < 11 then ⟨7, by decide⟩
  else ⟨8, by decide⟩

/-- Auxiliary definition `isSep13` in `Family3Ladder6`. -/
def isSep13 (act : Fin 13 → Bool) (f : Fin 13 → Bool) (h : Fin 13) : Bool :=
  allFin 13 (fun s => if act s && (s != h) then (f s != f h) else true)

/-- Auxiliary definition `ofNoSep3` in `Family3Ladder6`. -/
def ofNoSep3 (bmask nA nB nC : Nat) (h : Fin 13) : Bool :=
  let act := ofSlotPresent3 bmask nA nB nC
  let baseOk := allFin 22 (fun idx => !isSep13 act (fun s => basePattern3 idx (ofSlotRole3 s)) h)
  let stepAOk := allFin 3 (fun cA => allFin 3 (fun cB =>
    !isSep13 act (fun s =>
      if s.val < 6 then (s.val == 1 || s.val == 2 || s.val == 3 || s.val == 4 || s.val == 5)
      else if s.val == 6 then false
      else if s.val < 9 then decide (cA.val ≤ s.val - 7)
      else if s.val < 11 then decide (s.val - 9 < cB.val)
      else true) h))
  let stepBOk := allFin 3 (fun cA => allFin 3 (fun cB => allFin 3 (fun cC =>
    !isSep13 act (fun s =>
      if s.val < 6 then (s.val == 1 || s.val == 4 || s.val == 5)
      else if s.val == 6 then false
      else if s.val < 9 then decide (cA.val ≤ s.val - 7)
      else if s.val < 11 then decide (s.val - 9 < cB.val)
      else decide (cC.val ≤ s.val - 11)) h)))
  let stepCOk := allFin 3 (fun cB => allFin 3 (fun cC =>
    !isSep13 act (fun s =>
      if s.val < 6 then (s.val == 0 || s.val == 1 || s.val == 3 || s.val == 4 || s.val == 5)
      else if s.val == 6 then false
      else if s.val < 9 then true
      else if s.val < 11 then decide (s.val - 9 < cB.val)
      else decide (cC.val ≤ s.val - 11)) h))
  act h && baseOk && stepAOk && stepBOk && stepCOk

/-- Auxiliary definition `checkOF3Code` in `Family3Ladder6`. -/
def checkOF3Code (code : Nat) : Bool :=
  let bmask := code / 27
  let rem := code % 27
  let nA := rem / 9; let nB := (rem % 9) / 3; let nC := rem % 3
  let sz := popMask7Of3 bmask + nA + nB + nC
  if 6 ≤ sz && sz % 2 == 0 then
    let ch := pickHeavy3OF bmask nA nB nC
    if hch : ch < 13 then
      ofNoSep3 bmask nA nB nC ⟨ch, hch⟩
    else if ch == 13 then
      (sz == 6) && (!bmask.testBit 4) && ofNoSep3 (bmask + 16) nA nB nC ⟨4, by decide⟩
    else if ch == 14 then
      (sz == 6) && (fallbackTripleIdx3 bmask nA nB nC).isSome
    else false
  else true

theorem checkOF3_c00 : allPow2 8 0    (fun c => if c < 256  then checkOF3Code c else true) = true := by decide
theorem checkOF3_c01 : allPow2 8 256  (fun c => if c < 512  then checkOF3Code c else true) = true := by decide
theorem checkOF3_c02 : allPow2 8 512  (fun c => if c < 768  then checkOF3Code c else true) = true := by decide
theorem checkOF3_c03 : allPow2 8 768  (fun c => if c < 1024 then checkOF3Code c else true) = true := by decide
theorem checkOF3_c04 : allPow2 8 1024 (fun c => if c < 1280 then checkOF3Code c else true) = true := by decide
theorem checkOF3_c05 : allPow2 8 1280 (fun c => if c < 1536 then checkOF3Code c else true) = true := by decide
theorem checkOF3_c06 : allPow2 8 1536 (fun c => if c < 1792 then checkOF3Code c else true) = true := by decide
theorem checkOF3_c07 : allPow2 8 1792 (fun c => if c < 2048 then checkOF3Code c else true) = true := by decide
theorem checkOF3_c08 : allPow2 8 2048 (fun c => if c < 2304 then checkOF3Code c else true) = true := by decide
theorem checkOF3_c09 : allPow2 8 2304 (fun c => if c < 2560 then checkOF3Code c else true) = true := by decide
theorem checkOF3_c10 : allPow2 8 2560 (fun c => if c < 2816 then checkOF3Code c else true) = true := by decide
theorem checkOF3_c11 : allPow2 8 2816 (fun c => if c < 3072 then checkOF3Code c else true) = true := by decide
theorem checkOF3_c12 : allPow2 8 3072 (fun c => if c < 3328 then checkOF3Code c else true) = true := by decide
theorem checkOF3_c13 : allPow2 8 3328 (fun c => if c < 3456 then checkOF3Code c else true) = true := by decide

theorem checkOF3_all (c : Nat) (hc : c < 3456) : checkOF3Code c = true := by
  by_cases h0 : c < 256
  · simpa [h0] using (allPow2_eq_true_iff 8 0 _).mp checkOF3_c00 c (Nat.zero_le _) (by omega)
  · by_cases h1 : c < 512
    · simpa [h1] using (allPow2_eq_true_iff 8 256 _).mp checkOF3_c01 c (by omega) (by omega)
    · by_cases h2 : c < 768
      · simpa [h2] using (allPow2_eq_true_iff 8 512 _).mp checkOF3_c02 c (by omega) (by omega)
      · by_cases h3 : c < 1024
        · simpa [h3] using (allPow2_eq_true_iff 8 768 _).mp checkOF3_c03 c (by omega) (by omega)
        · by_cases h4 : c < 1280
          · simpa [h4] using (allPow2_eq_true_iff 8 1024 _).mp checkOF3_c04 c (by omega) (by omega)
          · by_cases h5 : c < 1536
            · simpa [h5] using (allPow2_eq_true_iff 8 1280 _).mp checkOF3_c05 c (by omega) (by omega)
            · by_cases h6 : c < 1792
              · simpa [h6] using (allPow2_eq_true_iff 8 1536 _).mp checkOF3_c06 c (by omega) (by omega)
              · by_cases h7 : c < 2048
                · simpa [h7] using (allPow2_eq_true_iff 8 1792 _).mp checkOF3_c07 c (by omega) (by omega)
                · by_cases h8 : c < 2304
                  · simpa [h8] using (allPow2_eq_true_iff 8 2048 _).mp checkOF3_c08 c (by omega) (by omega)
                  · by_cases h9 : c < 2560
                    · simpa [h9] using (allPow2_eq_true_iff 8 2304 _).mp checkOF3_c09 c (by omega) (by omega)
                    · by_cases h10 : c < 2816
                      · simpa [h10] using (allPow2_eq_true_iff 8 2560 _).mp checkOF3_c10 c (by omega) (by omega)
                      · by_cases h11 : c < 3072
                        · simpa [h11] using (allPow2_eq_true_iff 8 2816 _).mp checkOF3_c11 c (by omega) (by omega)
                        · by_cases h12 : c < 3328
                          · simpa [h12] using (allPow2_eq_true_iff 8 3072 _).mp checkOF3_c12 c (by omega) (by omega)
                          · simpa [hc] using (allPow2_eq_true_iff 8 3328 _).mp checkOF3_c13 c (by omega) (by omega)

-- Exact ordered `adj_bc` checker on the 16 fallback triples!
/-- Auxiliary definition `digit3` in `Family3Ladder6`. -/
def digit3 (lcode i : Nat) : Nat := (lcode / (3 ^ i)) % 3

/-- Auxiliary definition `fbRoleVec3` in `Family3Ladder6`. -/
def fbRoleVec3 (bmask m lcode : Nat) : List (Fin 10) :=
  let b05 : List (Fin 10) := (listOfFin 6 (fun q => (q, bmask.testBit q.val))).filterMap
    (fun e => if e.2 then some ⟨e.1.val, by omega⟩ else none)
  let lads : List (Fin 10) := listOfFin m (fun i =>
    let d := digit3 lcode i.val
    if d == 0 then ⟨6, by decide⟩ else if d == 1 then ⟨7, by decide⟩ else ⟨8, by decide⟩)
  let bO : List (Fin 10) := if bmask.testBit 6 then [⟨9, by decide⟩] else []
  b05 ++ lads ++ bO

/-- Auxiliary definition `fbCountDigit3` in `Family3Ladder6`. -/
def fbCountDigit3 (lcode m d : Nat) : Nat :=
  sumFin m (fun i => if digit3 lcode i.val == d then 1 else 0)

/-- Auxiliary definition `fbAdjValid3` in `Family3Ladder6`. -/
def fbAdjValid3 (lcode abits m : Nat) : Bool :=
  allFin m (fun i =>
    if i.val + 1 < m then
      if abits.testBit i.val then (digit3 lcode i.val == 1) && (digit3 lcode (i.val + 1) == 2) else true
    else true)

/-- Auxiliary definition `fbGapOk3` in `Family3Ladder6`. -/
def fbGapOk3 (lcode abits m cutB cutA : Nat) : Bool :=
  allFin m (fun i =>
    if cutB ≤ i.val && i.val + 1 < cutA then
      let d0 := digit3 lcode i.val; let d1 := digit3 lcode (i.val + 1)
      (d0 < d1) && (!(d0 == 1 && d1 == 2) || abits.testBit i.val)
    else true)

/-- Auxiliary definition `isSepMask3` in `Family3Ladder6`. -/
def isSepMask3 (n : Nat) (f : Fin n → Bool) (h : Fin n) : Bool :=
  allFin n (fun i => if i == h then true else (f i != f h))

/-- Auxiliary definition `fbNoSep3` in `Family3Ladder6`. -/
def fbNoSep3 (roles : List (Fin 10)) (bPre m lcode abits hIdx : Nat) : Bool :=
  let n := roles.length
  if hh : hIdx < n then
    let rAt (i : Fin n) : Fin 10 := roles.get ⟨i.val, i.isLt⟩
    let baseOk := allFin 22 (fun idx => !isSepMask3 n (fun i => basePattern3 idx (rAt i)) ⟨hIdx, hh⟩)
    let stepOk := allFin (m + 1) (fun cB => allFin (m + 1) (fun cA =>
      if cB.val ≤ cA.val && fbGapOk3 lcode abits m cB.val cA.val then
        let patA (i : Fin n) : Bool :=
          let r := rAt i
          if r.val < 6 then (r.val == 1 || r.val == 2 || r.val == 3 || r.val == 4 || r.val == 5)
          else if r.val == 9 then false
          else if r.val == 8 then true
          else let li := i.val - bPre; if r.val == 6 then decide (cA.val ≤ li) else decide (li < cB.val)
        let patB (i : Fin n) : Bool :=
          let r := rAt i
          if r.val < 6 then (r.val == 1 || r.val == 4 || r.val == 5)
          else if r.val == 9 then false
          else let li := i.val - bPre; if r.val == 7 then decide (li < cB.val) else decide (cA.val ≤ li)
        let patC (i : Fin n) : Bool :=
          let r := rAt i
          if r.val < 6 then (r.val == 0 || r.val == 1 || r.val == 3 || r.val == 4 || r.val == 5)
          else if r.val == 9 then false
          else if r.val == 6 then true
          else let li := i.val - bPre; if r.val == 7 then decide (li < cB.val) else decide (cA.val ≤ li)
        let okA := !isSepMask3 n patA ⟨hIdx, hh⟩
        let okB := !isSepMask3 n patB ⟨hIdx, hh⟩
        let okC := if cB.val == cA.val && 0 < cB.val && cB.val < m && abits.testBit (cB.val - 1) then true
                   else !isSepMask3 n patC ⟨hIdx, hh⟩
        okA && okB && okC
      else true))
    baseOk && stepOk
  else false

/-- Auxiliary definition `checkFBOneTriple` in `Family3Ladder6`. -/
def checkFBOneTriple (idx : Fin 16) (lcode : Nat) : Bool :=
  let (bmask, nA, nB, nC) := fallbackTripleSpec3 idx
  let m := nA + nB + nC
  if lcode < 3 ^ m && fbCountDigit3 lcode m 0 == nA && fbCountDigit3 lcode m 1 == nB && fbCountDigit3 lcode m 2 == nC then
    let bPre := sumFin 6 (fun q => if bmask.testBit q.val then 1 else 0)
    let abLim := if m == 0 then 1 else 2 ^ (m - 1)
    allFin 32 (fun ab =>
      if ab.val < abLim && fbAdjValid3 lcode ab.val m then
        let ch := pickHeavy3FB idx lcode ab.val
        if ch < 6 then
          fbNoSep3 (fbRoleVec3 bmask m lcode) bPre m lcode ab.val ch
        else if ch == 6 then
          (!bmask.testBit 4) &&
          let bmask7 := bmask + 16
          let bPre7 := sumFin 6 (fun q => if bmask7.testBit q.val then 1 else 0)
          let h4 := sumFin 4 (fun q => if bmask.testBit q.val then 1 else 0)
          fbNoSep3 (fbRoleVec3 bmask7 m lcode) bPre7 m lcode ab.val h4
        else false
      else true)
  else true

-- Check each of the 16 fallback triples via fast `allPow2` (triple 0 has 90 perms/156 cfgs, triples 1-15 have <=57 cfgs!):
theorem checkFB3_t0 : allPow2 10 0 (fun lc => if lc < 729 then checkFBOneTriple ⟨0, by decide⟩ lc else true) = true := by decide
theorem checkFB3_t1 : allPow2 8 0 (fun lc => if lc < 243 then checkFBOneTriple ⟨1, by decide⟩ lc else true) = true := by decide
theorem checkFB3_t2 : allPow2 8 0 (fun lc => if lc < 243 then checkFBOneTriple ⟨2, by decide⟩ lc else true) = true := by decide
theorem checkFB3_t3 : allPow2 8 0 (fun lc => if lc < 243 then checkFBOneTriple ⟨3, by decide⟩ lc else true) = true := by decide
theorem checkFB3_t4 : allPow2 8 0 (fun lc => if lc < 243 then checkFBOneTriple ⟨4, by decide⟩ lc else true) = true := by decide
theorem checkFB3_t5 : allPow2 8 0 (fun lc => if lc < 243 then checkFBOneTriple ⟨5, by decide⟩ lc else true) = true := by decide
theorem checkFB3_t6_15 :
    allFin 10 (fun j =>
      let idx : Fin 16 := ⟨j.val + 6, by omega⟩
      allPow2 7 0 (fun lc => if lc < 81 then checkFBOneTriple idx lc else true)) = true := by decide

/-! ### Bridge from Concrete Subset `M : Fin (6 + k + 1) → Bool` to Zero-Sep Flower / Flower7 -/

theorem ofSlotRole3_same_block : ∀ s1 s2 : Fin 13,
    ofSlotRole3 s1 = ofSlotRole3 s2 →
    (s1.val < 7 ↔ s2.val < 7) ∧ (s1.val < 9 ↔ s2.val < 9) ∧ (s1.val < 11 ↔ s2.val < 11) := by decide

theorem decide_le_eq_of_lt_eq_3 {a b c d : Nat}
    (h : decide (a < b) = decide (c < d)) :
    decide (b ≤ a) = decide (d ≤ c) := by
  by_cases h1 : a < b
  · have h2 : c < d := of_decide_eq_true (h.symm.trans (decide_eq_true h1))
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]
  · have h2 : ¬ (c < d) := fun hc => h1 (of_decide_eq_true (h.trans (decide_eq_true hc)))
    rw [decide_eq_true (by omega), decide_eq_true (by omega)]

theorem fallbackTripleSpec3_of_idx (bmask nA nB nC : Nat) (idx : Fin 16)
    (h : fallbackTripleIdx3 bmask nA nB nC = some idx) :
    fallbackTripleSpec3 idx = (bmask, nA, nB, nC) := by
  unfold fallbackTripleIdx3 at h
  split at h <;> (try cases h) <;> rfl

theorem checkFB3_pow_6_15 :
    allFin 10 (fun j =>
      decide (3 ^ ((fallbackTripleSpec3 ⟨j.val + 6, by omega⟩).2.1 +
        (fallbackTripleSpec3 ⟨j.val + 6, by omega⟩).2.2.1 +
        (fallbackTripleSpec3 ⟨j.val + 6, by omega⟩).2.2.2) ≤ 81)) = true := by decide

theorem checkFB3_all (idx : Fin 16) (lcode : Nat)
    (hlt : lcode < 3 ^ ((fallbackTripleSpec3 idx).2.1 + (fallbackTripleSpec3 idx).2.2.1 + (fallbackTripleSpec3 idx).2.2.2)) :
    checkFBOneTriple idx lcode = true := by
  by_cases h6 : idx.val < 6
  · rcases idx with ⟨iv, hiv⟩; dsimp only at h6
    match iv with
    | 0 =>
      have h0 : (⟨0, hiv⟩ : Fin 16) = ⟨0, by decide⟩ := rfl
      rw [h0] at hlt ⊢
      have hp : 3 ^ ((fallbackTripleSpec3 ⟨0, by decide⟩).2.1 + (fallbackTripleSpec3 ⟨0, by decide⟩).2.2.1 + (fallbackTripleSpec3 ⟨0, by decide⟩).2.2.2) ≤ 729 := by decide
      have hlt' : lcode < 729 := by omega
      simpa [hlt'] using (allPow2_eq_true_iff 10 0 _).mp checkFB3_t0 lcode (Nat.zero_le _) (by omega)
    | 1 =>
      have h0 : (⟨1, hiv⟩ : Fin 16) = ⟨1, by decide⟩ := rfl
      rw [h0] at hlt ⊢
      have hp : 3 ^ ((fallbackTripleSpec3 ⟨1, by decide⟩).2.1 + (fallbackTripleSpec3 ⟨1, by decide⟩).2.2.1 + (fallbackTripleSpec3 ⟨1, by decide⟩).2.2.2) ≤ 243 := by decide
      have hlt' : lcode < 243 := by omega
      simpa [hlt'] using (allPow2_eq_true_iff 8 0 _).mp checkFB3_t1 lcode (Nat.zero_le _) (by omega)
    | 2 =>
      have h0 : (⟨2, hiv⟩ : Fin 16) = ⟨2, by decide⟩ := rfl
      rw [h0] at hlt ⊢
      have hp : 3 ^ ((fallbackTripleSpec3 ⟨2, by decide⟩).2.1 + (fallbackTripleSpec3 ⟨2, by decide⟩).2.2.1 + (fallbackTripleSpec3 ⟨2, by decide⟩).2.2.2) ≤ 243 := by decide
      have hlt' : lcode < 243 := by omega
      simpa [hlt'] using (allPow2_eq_true_iff 8 0 _).mp checkFB3_t2 lcode (Nat.zero_le _) (by omega)
    | 3 =>
      have h0 : (⟨3, hiv⟩ : Fin 16) = ⟨3, by decide⟩ := rfl
      rw [h0] at hlt ⊢
      have hp : 3 ^ ((fallbackTripleSpec3 ⟨3, by decide⟩).2.1 + (fallbackTripleSpec3 ⟨3, by decide⟩).2.2.1 + (fallbackTripleSpec3 ⟨3, by decide⟩).2.2.2) ≤ 243 := by decide
      have hlt' : lcode < 243 := by omega
      simpa [hlt'] using (allPow2_eq_true_iff 8 0 _).mp checkFB3_t3 lcode (Nat.zero_le _) (by omega)
    | 4 =>
      have h0 : (⟨4, hiv⟩ : Fin 16) = ⟨4, by decide⟩ := rfl
      rw [h0] at hlt ⊢
      have hp : 3 ^ ((fallbackTripleSpec3 ⟨4, by decide⟩).2.1 + (fallbackTripleSpec3 ⟨4, by decide⟩).2.2.1 + (fallbackTripleSpec3 ⟨4, by decide⟩).2.2.2) ≤ 243 := by decide
      have hlt' : lcode < 243 := by omega
      simpa [hlt'] using (allPow2_eq_true_iff 8 0 _).mp checkFB3_t4 lcode (Nat.zero_le _) (by omega)
    | 5 =>
      have h0 : (⟨5, hiv⟩ : Fin 16) = ⟨5, by decide⟩ := rfl
      rw [h0] at hlt ⊢
      have hp : 3 ^ ((fallbackTripleSpec3 ⟨5, by decide⟩).2.1 + (fallbackTripleSpec3 ⟨5, by decide⟩).2.2.1 + (fallbackTripleSpec3 ⟨5, by decide⟩).2.2.2) ≤ 243 := by decide
      have hlt' : lcode < 243 := by omega
      simpa [hlt'] using (allPow2_eq_true_iff 8 0 _).mp checkFB3_t5 lcode (Nat.zero_le _) (by omega)
    | _ + 6 => omega
  · have hp1 := allFin_eq_true_iff.mp checkFB3_pow_6_15 ⟨idx.val - 6, by omega⟩
    have hidx_eq : (⟨idx.val - 6 + 6, by omega⟩ : Fin 16) = idx := Fin.ext (by dsimp; omega)
    dsimp only at hp1; rw [hidx_eq] at hp1
    have hp : 3 ^ ((fallbackTripleSpec3 idx).2.1 + (fallbackTripleSpec3 idx).2.2.1 + (fallbackTripleSpec3 idx).2.2.2) ≤ 81 :=
      of_decide_eq_true hp1
    have hlt' : lcode < 81 := by omega
    have hall := allFin_eq_true_iff.mp checkFB3_t6_15 ⟨idx.val - 6, by omega⟩
    have h1 := (allPow2_eq_true_iff 7 0 _).mp hall lcode (Nat.zero_le _) (by omega)
    dsimp only at h1; rw [hidx_eq] at h1; simpa [hlt'] using h1

theorem nat_testBit_eq_mod2 (x k : Nat) :
    x.testBit k = decide ((x / 2 ^ k) % 2 = 1) := by
  unfold Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  have h2 : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  match h : (x / 2 ^ k) % 2 with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => omega

theorem sumFin_base3_lt (n : Nat) (f : Fin n → Nat) (hf : ∀ i, f i < 3) :
    sumFin n (fun i => f i * 3 ^ i.val) < 3 ^ n := by
  induction n with
  | zero => simp [sumFin]
  | succ n' ihn =>
    simp only [sumFin, Fin.val_castSucc, Fin.val_last, Nat.pow_succ]
    have h1 := ihn (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf (Fin.last n')
    have hmul : f (Fin.last n') * 3 ^ n' ≤ 2 * 3 ^ n' := Nat.mul_le_mul_right (3 ^ n') (by omega)
    omega

theorem sumFin_base3_digit (n : Nat) (f : Fin n → Nat) (hf : ∀ j, f j < 3) (i : Fin n) :
    digit3 (sumFin n (fun j => f j * 3 ^ j.val)) i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n' ihn =>
    unfold digit3 at *
    have hlo : sumFin n' (fun j => f j.castSucc * 3 ^ j.val) < 3 ^ n' :=
      sumFin_base3_lt n' (fun j => f j.castSucc) (fun j => hf j.castSucc)
    simp only [sumFin, Fin.val_castSucc, Fin.val_last]
    refine Fin.lastCases ?_ ?_ i
    · have h3pos : 0 < 3 ^ n' := Nat.pow_pos (by decide)
      have hdiv : (sumFin n' (fun j => f j.castSucc * 3 ^ j.val) + f (Fin.last n') * 3 ^ n') / 3 ^ n' = f (Fin.last n') := by
        rw [Nat.add_mul_div_right _ _ h3pos, Nat.div_eq_of_lt hlo, Nat.zero_add]
      have hlt3 := hf (Fin.last n')
      simp only [Fin.val_last]; rw [hdiv, Nat.mod_eq_of_lt hlt3]
    · intro j0
      have hpow_split : 3 ^ n' = 3 ^ j0.val * (3 * 3 ^ (n' - 1 - j0.val)) := by
        have h1 : n' = j0.val + (1 + (n' - 1 - j0.val)) := by omega
        conv => lhs; rw [h1, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      have h3pos : 0 < 3 ^ j0.val := Nat.pow_pos (by decide)
      have hmul_div : (sumFin n' (fun j => f j.castSucc * 3 ^ j.val) + f (Fin.last n') * 3 ^ n') / 3 ^ j0.val =
          sumFin n' (fun j => f j.castSucc * 3 ^ j.val) / 3 ^ j0.val + (f (Fin.last n') * 3 ^ (n' - 1 - j0.val)) * 3 := by
        have hrew : f (Fin.last n') * 3 ^ n' = ((f (Fin.last n') * 3 ^ (n' - 1 - j0.val)) * 3) * 3 ^ j0.val := by
          rw [hpow_split, Nat.mul_comm (3 ^ j0.val), ← Nat.mul_assoc, Nat.mul_comm 3, ← Nat.mul_assoc]
        rw [hrew, Nat.add_mul_div_right _ _ h3pos]
      simp only [Fin.val_castSucc]; rw [hmul_div, Nat.add_mul_mod_self_right]
      exact ihn (fun j => f j.castSucc) (fun j => hf j.castSucc) j0

theorem sumFin_base2_lt (n : Nat) (f : Fin n → Bool) :
    sumFin n (fun i => if f i then 2 ^ i.val else 0) < 2 ^ n := by
  induction n with
  | zero => simp [sumFin]
  | succ n' ihn =>
    simp only [sumFin, Fin.val_castSucc, Fin.val_last, Nat.pow_succ]
    have h1 := ihn (fun i => f i.castSucc)
    cases f (Fin.last n') <;> simp <;> omega

theorem sumFin_base2_testBit (n : Nat) (f : Fin n → Bool) (i : Fin n) :
    (sumFin n (fun j => if f j then 2 ^ j.val else 0)).testBit i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n' ihn =>
    have hlo : sumFin n' (fun j => if f j.castSucc then 2 ^ j.val else 0) < 2 ^ n' :=
      sumFin_base2_lt n' (fun j => f j.castSucc)
    simp only [sumFin, Fin.val_castSucc, Fin.val_last]
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.val_last]
      cases hfl : f (Fin.last n')
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [nat_testBit_eq_mod2, Nat.div_eq_of_lt hlo]; rfl
      · simp only [↓reduceIte]
        have hdiv : (sumFin n' (fun j => if f j.castSucc then 2 ^ j.val else 0) + 2 ^ n') / 2 ^ n' = 1 := by
          have := Nat.add_mul_div_right (sumFin n' (fun j => if f j.castSucc then 2 ^ j.val else 0)) 1 (Nat.pow_pos (a := 2) (n := n') (by decide))
          simp only [Nat.one_mul, Nat.div_eq_of_lt hlo, Nat.zero_add] at this; exact this
        rw [nat_testBit_eq_mod2, hdiv]; rfl
    · intro j0
      simp only [Fin.val_castSucc]
      cases hfl : f (Fin.last n')
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ihn (fun j => f j.castSucc) j0
      · simp only [↓reduceIte]
        have hpow : 2 ^ n' = (2 * 2 ^ (n' - 1 - j0.val)) * 2 ^ j0.val := by
          have h1 : n' = (1 + (n' - 1 - j0.val)) + j0.val := by omega
          conv => lhs; rw [h1, Nat.pow_add, Nat.pow_add, Nat.pow_one]
        have hdiv : (sumFin n' (fun j => if f j.castSucc then 2 ^ j.val else 0) + 2 ^ n') / 2 ^ j0.val =
            sumFin n' (fun j => if f j.castSucc then 2 ^ j.val else 0) / 2 ^ j0.val + 2 * 2 ^ (n' - 1 - j0.val) := by
          rw [hpow, Nat.add_mul_div_right _ _ (Nat.pow_pos (a := 2) (n := j0.val) (by decide))]
        rw [nat_testBit_eq_mod2, hdiv, Nat.add_mul_mod_self_left, ← nat_testBit_eq_mod2]
        exact ihn (fun j => f j.castSucc) j0

theorem sumFin_base2_lt_last_false (n : Nat) (f : Fin (n + 1) → Bool)
    (hlf : f (Fin.last n) = false) :
    sumFin (n + 1) (fun j => if f j then 2 ^ j.val else 0) < 2 ^ n := by
  simp only [sumFin, Fin.val_castSucc, hlf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  exact sumFin_base2_lt n (fun j => f j.castSucc)

theorem sumFin_cast_eq {m n : Nat} (h : m = n) (f : Fin m → Nat) :
    sumFin m f = sumFin n (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem bool_prefix_le2_3 (m : Nat) (hm : m ≤ 2) (f : Fin m → Bool)
    (hmono : ∀ a b : Fin m, a.val < b.val → f b = true → f a = true) :
    sumFin m (fun j => if f j then 1 else 0) < 3 ∧
    ∀ i : Fin m, f i = decide (i.val < sumFin m (fun j => if f j then 1 else 0)) := by
  match m with
  | 0 => exact ⟨by change 0 < 3; decide, fun i => Fin.elim0 i⟩
  | 1 =>
    refine ⟨?_, ?_⟩
    · simp only [sumFin]
      change 0 + (if f ⟨0, by decide⟩ then 1 else 0) < 3
      cases f ⟨0, by decide⟩ <;> decide
    · intro i; have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hi
      have hsum : sumFin 1 (fun j => if f j then 1 else 0) = if f ⟨0, by decide⟩ then 1 else 0 := by simp [sumFin]
      rw [hsum]
      cases h0 : f ⟨0, by decide⟩ <;> simp
  | 2 =>
    have h01 := hmono ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    refine ⟨?_, ?_⟩
    · simp only [sumFin]
      change (0 + (if f ⟨0, by decide⟩ then 1 else 0)) + (if f ⟨1, by decide⟩ then 1 else 0) < 3
      cases f ⟨0, by decide⟩ <;> cases f ⟨1, by decide⟩ <;> decide
    · intro ⟨iv, hiv⟩; simp only [sumFin]
      change f ⟨iv, hiv⟩ = decide (iv < (0 + (if f ⟨0, by decide⟩ then 1 else 0)) + (if f ⟨1, by decide⟩ then 1 else 0))
      match iv with
      | 0 =>
        cases hf0 : f ⟨0, by decide⟩ <;> cases hf1 : f ⟨1, by decide⟩
        · rfl
        · exfalso; rw [hf0] at h01; exact Bool.false_ne_true (h01 hf1)
        · rfl
        · rfl
      | 1 =>
        cases hf0 : f ⟨0, by decide⟩ <;> cases hf1 : f ⟨1, by decide⟩
        · rfl
        · exfalso; rw [hf0] at h01; exact Bool.false_ne_true (h01 hf1)
        · rfl
        · rfl
      | _ + 2 => omega
  | _ + 3 => omega

theorem family3_bridge_of (k : Nat) (M M' : Fin (6 + k + 1) → Bool)
    (bmask' : Nat) (hSlot : Fin 13)
    (hA_le2 : cardBool (fun p => M p && (partyRole3 k p == ⟨6, by decide⟩)) ≤ 2)
    (hB_le2 : cardBool (fun p => M p && (partyRole3 k p == ⟨7, by decide⟩)) ≤ 2)
    (hC_le2 : cardBool (fun p => M p && (partyRole3 k p == ⟨8, by decide⟩)) ≤ 2)
    (hb'_bit : ∀ q : Fin 7, bmask'.testBit q.val = M' (liftBaseParty k q))
    (hM'_lad : ∀ p : Fin (6 + k + 1), 6 ≤ p.val → p.val < 6 + k → M' p = M p)
    (hofOk : ofNoSep3 bmask'
      (cardBool (fun p => M p && (partyRole3 k p == ⟨6, by decide⟩)))
      (cardBool (fun p => M p && (partyRole3 k p == ⟨7, by decide⟩)))
      (cardBool (fun p => M p && (partyRole3 k p == ⟨8, by decide⟩))) hSlot = true) :
    ∃ h : Fin (6 + k + 1), M' h = true ∧
      (∀ e ∈ termsL3 k ++ termsR3 k, isSeparating M' h e.2 = false) ∧
      (∀ hq : hSlot.val < 7, h = liftBaseParty k ⟨hSlot.val, hq⟩) := by
  let MA : Fin (6 + k + 1) → Bool := fun p => M p && (partyRole3 k p == ⟨6, by decide⟩)
  let MB : Fin (6 + k + 1) → Bool := fun p => M p && (partyRole3 k p == ⟨7, by decide⟩)
  let MC : Fin (6 + k + 1) → Bool := fun p => M p && (partyRole3 k p == ⟨8, by decide⟩)
  let nA := cardBool MA; let nB := cardBool MB; let nC := cardBool MC
  have hBaseL_role : ∀ (i : Fin 10) (p : Fin (6 + k + 1)), sub3BaseL k i p = baseRole3L i (partyRole3 k p) := sub3BaseL_eq_baseRole3L k
  have hBaseR_role : ∀ (j : Fin 12) (p : Fin (6 + k + 1)), sub3BaseR k j p = baseRole3R j (partyRole3 k p) := sub3BaseR_eq_baseRole3R k
  unfold ofNoSep3 at hofOk
  simp only [Bool.and_eq_true] at hofOk
  rcases hofOk with ⟨⟨⟨⟨hact_h, hbaseOk⟩, hstepAOk⟩, hstepBOk⟩, hstepCOk⟩
  let slotParty (s : Fin 13) (hs : ofSlotPresent3 bmask' nA nB nC s = true) : Fin (6 + k + 1) :=
    if h7 : s.val < 7 then liftBaseParty k ⟨s.val, h7⟩
    else if h9 : s.val < 9 then sortedTupleOfPred MA ⟨s.val - 7, by unfold ofSlotPresent3 at hs; simp [h7, h9] at hs; exact hs⟩
    else if h11 : s.val < 11 then sortedTupleOfPred MB ⟨s.val - 9, by unfold ofSlotPresent3 at hs; simp [h7, h9, h11] at hs; exact hs⟩
    else sortedTupleOfPred MC ⟨s.val - 11, by unfold ofSlotPresent3 at hs; simp [h7, h9, h11] at hs; exact hs⟩
  have hslot_mem : ∀ s hs, M' (slotParty s hs) = true := by
    intro s hs; dsimp only [slotParty]
    by_cases h7 : s.val < 7
    · simp only [h7, ↓reduceDIte]; unfold ofSlotPresent3 at hs; simp [h7] at hs
      rw [← hb'_bit ⟨s.val, h7⟩]; exact hs
    · have hM_of_lad : ∀ p, M p = true → (partyRole3 k p = ⟨6, by decide⟩ ∨ partyRole3 k p = ⟨7, by decide⟩ ∨ partyRole3 k p = ⟨8, by decide⟩) → M' p = true := by
        intro p hMp hr
        have hbounds : 6 ≤ p.val ∧ p.val < 6 + k := by
          unfold partyRole3 at hr
          by_cases hlt6 : p.val < 6
          · simp [hlt6] at hr; rcases hr with h | h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
          · by_cases hltk : p.val < 6 + k
            · exact ⟨by omega, hltk⟩
            · simp [hlt6, hltk] at hr
        rw [hM'_lad p hbounds.1 hbounds.2]; exact hMp
      by_cases h9 : s.val < 9
      · simp only [h7, h9, ↓reduceDIte]
        have hm := (Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MA ⟨s.val - 7, by unfold ofSlotPresent3 at hs; simp [h7, h9] at hs; exact hs⟩)
        exact hM_of_lad _ hm.1 (Or.inl (beq_iff_eq.mp hm.2))
      · by_cases h11 : s.val < 11
        · simp only [h7, h9, h11, ↓reduceDIte]
          have hm := (Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MB ⟨s.val - 9, by unfold ofSlotPresent3 at hs; simp [h7, h9, h11] at hs; exact hs⟩)
          exact hM_of_lad _ hm.1 (Or.inr (Or.inl (beq_iff_eq.mp hm.2)))
        · simp only [h7, h9, h11, ↓reduceDIte]
          have hm := (Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MC ⟨s.val - 11, by unfold ofSlotPresent3 at hs; simp [h7, h9, h11] at hs; exact hs⟩)
          exact hM_of_lad _ hm.1 (Or.inr (Or.inr (beq_iff_eq.mp hm.2)))
  have hslot_role : ∀ s hs, partyRole3 k (slotParty s hs) = ofSlotRole3 s := by
    intro s hs; dsimp only [slotParty]; unfold ofSlotRole3
    by_cases h7 : s.val < 7
    · simp only [h7, ↓reduceDIte]; rw [partyRole3_liftBaseParty]; unfold baseRoleOfFin7Of3
      by_cases h6 : s.val < 6
      · simp [h6]
      · have hs6 : s.val = 6 := by omega
        simp [hs6]
    · have h6 : ¬ (s.val < 6) := (by omega); have hne6 : (s.val == 6) = false := beq_false_of_ne (by omega)
      by_cases h9 : s.val < 9
      · simp only [h7, h9, h6, hne6, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MA ⟨s.val - 7, by unfold ofSlotPresent3 at hs; simp [h7, h9] at hs; exact hs⟩)).2
      · by_cases h11 : s.val < 11
        · simp only [h7, h9, h11, h6, hne6, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MB ⟨s.val - 9, by unfold ofSlotPresent3 at hs; simp [h7, h9, h11] at hs; exact hs⟩)).2
        · simp only [h7, h9, h11, h6, hne6, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MC ⟨s.val - 11, by unfold ofSlotPresent3 at hs; simp [h7, h9, h11] at hs; exact hs⟩)).2
  have hslot_inj : ∀ s1 hs1 s2 hs2, slotParty s1 hs1 = slotParty s2 hs2 → s1 = s2 := by
    intro s1 hs1 s2 hs2 heq
    have hr := congrArg (partyRole3 k) heq; rw [hslot_role s1 hs1, hslot_role s2 hs2] at hr
    rcases ofSlotRole3_same_block s1 s2 hr with ⟨h7b, h9b, h11b⟩
    by_cases h1 : s1.val < 7
    · have h2 : s2.val < 7 := h7b.mp h1
      dsimp only [slotParty] at heq; simp only [h1, h2, ↓reduceDIte] at heq
      have hinj7 := inj_of_strictMono (fun _ _ h => liftBaseParty_strictMono k h) ⟨s1.val, h1⟩ ⟨s2.val, h2⟩ heq
      exact Fin.ext (congrArg (fun x : Fin 7 => x.val) hinj7)
    · have h2 : ¬ (s2.val < 7) := fun h => h1 (h7b.mpr h)
      by_cases h19 : s1.val < 9
      · have h29 : s2.val < 9 := h9b.mp h19
        dsimp only [slotParty] at heq; simp only [h1, h19, h2, h29, ↓reduceDIte] at heq
        have := congrArg Fin.val (inj_of_strictMono (sortedTupleOfPred_strictMono MA) _ _ heq); dsimp at this; exact Fin.ext (by omega)
      · have h29 : ¬ (s2.val < 9) := fun h => h19 (h9b.mpr h)
        by_cases h111 : s1.val < 11
        · have h211 : s2.val < 11 := h11b.mp h111
          dsimp only [slotParty] at heq; simp only [h1, h19, h111, h2, h29, h211, ↓reduceDIte] at heq
          have := congrArg Fin.val (inj_of_strictMono (sortedTupleOfPred_strictMono MB) _ _ heq); dsimp at this; exact Fin.ext (by omega)
        · have h211 : ¬ (s2.val < 11) := fun h => h111 (h11b.mpr h)
          dsimp only [slotParty] at heq; simp only [h1, h19, h111, h2, h29, h211, ↓reduceDIte] at heq
          have := congrArg Fin.val (inj_of_strictMono (sortedTupleOfPred_strictMono MC) _ _ heq); dsimp at this; exact Fin.ext (by omega)
  let hP := slotParty hSlot hact_h
  have hnoSep_pat : ∀ (X : Fin (6 + k + 1) → Bool) (pat : Fin 13 → Bool),
      (∀ s hs, X (slotParty s hs) = pat s) →
      (!isSep13 (ofSlotPresent3 bmask' nA nB nC) pat hSlot) = true →
      isSeparating M' hP X = false := by
    intro X pat hmatch hns
    cases hsep : isSeparating M' hP X with
    | false => rfl
    | true =>
      exfalso; have hallM := allFin_eq_true_iff.mp hsep
      have hsep13 : isSep13 (ofSlotPresent3 bmask' nA nB nC) pat hSlot = true := by
        unfold isSep13; rw [allFin_eq_true_iff]; intro s
        by_cases hcond : (ofSlotPresent3 bmask' nA nB nC s && (s != hSlot)) = true
        · simp only [hcond, ↓reduceIte]
          rcases (Bool.and_eq_true _ _).mp hcond with ⟨hs, hne⟩
          have hneP : slotParty s hs ≠ hP := fun heq => (bne_iff_ne.mp hne) (hslot_inj s hs hSlot hact_h heq)
          have hm := hallM (slotParty s hs)
          simp only [hslot_mem s hs, bne_iff_ne.mpr hneP, Bool.and_self, ↓reduceIte] at hm
          rw [hmatch s hs, hmatch hSlot hact_h] at hm; exact hm
        · have hcf : (ofSlotPresent3 bmask' nA nB nC s && (s != hSlot)) = false :=
            Bool.eq_false_iff.mpr hcond
          simp [hcf]
      rw [hsep13] at hns; simp at hns
  have hA_info : ∀ (idx : Fin nA), let p := sortedTupleOfPred MA idx; 6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 3 = 0 := by
    intro idx; have hr := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MA idx)).2
    unfold partyRole3 at hr; by_cases h6 : (sortedTupleOfPred MA idx).val < 6
    · simp [h6] at hr; have := congrArg Fin.val hr; dsimp at this; omega
    · by_cases hlt : (sortedTupleOfPred MA idx).val < 6 + k
      · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte] at hr
        by_cases h0 : ((sortedTupleOfPred MA idx).val - 6) % 3 = 0
        · exact ⟨by omega, hlt, h0⟩
        · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hr; split at hr <;> simp at hr
      · simp [h6, hlt] at hr
  have hB_info : ∀ (idx : Fin nB), let p := sortedTupleOfPred MB idx; 6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 3 = 1 := by
    intro idx; have hr := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MB idx)).2
    unfold partyRole3 at hr; by_cases h6 : (sortedTupleOfPred MB idx).val < 6
    · simp [h6] at hr; have := congrArg Fin.val hr; dsimp at this; omega
    · by_cases hlt : (sortedTupleOfPred MB idx).val < 6 + k
      · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte] at hr
        by_cases h0 : ((sortedTupleOfPred MB idx).val - 6) % 3 = 0
        · simp [h0] at hr
        · by_cases h1 : ((sortedTupleOfPred MB idx).val - 6) % 3 = 1
          · exact ⟨by omega, hlt, h1⟩
          · simp [beq_false_of_ne h0, beq_false_of_ne h1] at hr
      · simp [h6, hlt] at hr
  have hC_info : ∀ (idx : Fin nC), let p := sortedTupleOfPred MC idx; 6 ≤ p.val ∧ p.val < 6 + k ∧ (p.val - 6) % 3 = 2 := by
    intro idx; have hr := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (sortedTupleOfPred_mem MC idx)).2
    unfold partyRole3 at hr; by_cases h6 : (sortedTupleOfPred MC idx).val < 6
    · simp [h6] at hr; have := congrArg Fin.val hr; dsimp at this; omega
    · by_cases hlt : (sortedTupleOfPred MC idx).val < 6 + k
      · simp only [h6, hlt, ↓reduceDIte, ↓reduceIte] at hr
        by_cases h0 : ((sortedTupleOfPred MC idx).val - 6) % 3 = 0
        · simp [h0] at hr
        · by_cases h1 : ((sortedTupleOfPred MC idx).val - 6) % 3 = 1
          · simp [h1] at hr
          · exact ⟨by omega, hlt, by omega⟩
      · simp [h6, hlt] at hr
  have hStepA : ∀ (tA tB : Nat) (Y : Fin (6 + k + 1) → Bool),
      (∀ p, Y p = ((p.val == 4) || (p.val == 5) || isALadGe3 k tA p || isBPre3 k tB p || isC3 k p || (p.val == 3))) →
      isSeparating M' hP Y = false := by
    intro tA tB Y hY
    have hA := bool_prefix_le2_3 nA hA_le2 (fun i => decide (((sortedTupleOfPred MA i).val - 6) / 3 < tA)) (fun a b hab hb => by simp only [decide_eq_true_eq] at *; have := sortedTupleOfPred_strictMono MA a b hab; omega)
    have hB := bool_prefix_le2_3 nB hB_le2 (fun i => decide (((sortedTupleOfPred MB i).val - 6) / 3 < tB)) (fun a b hab hb => by simp only [decide_eq_true_eq] at *; have := sortedTupleOfPred_strictMono MB a b hab; omega)
    let cA : Fin 3 := ⟨_, hA.1⟩; let cB : Fin 3 := ⟨_, hB.1⟩
    apply hnoSep_pat Y _ _ (allFin_eq_true_iff.mp (allFin_eq_true_iff.mp hstepAOk cA) cB)
    intro s hs; rw [hY]; dsimp only [slotParty]
    by_cases h7 : s.val < 7
    · simp only [h7, ↓reduceDIte]; unfold liftBaseParty isALadGe3 isBPre3 isBLadLt3 isC3 isCLadGe3
      by_cases h6 : s.val < 6
      · simp only [h6, ↓reduceDIte, ↓reduceIte]
        rcases s with ⟨sv, hsv⟩; dsimp only at h6 ⊢; match sv with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | m + 6 => omega
      · have hs6 : s.val = 6 := (by omega); simp [hs6] <;> omega
    · have h6 : ¬ (s.val < 6) := (by omega); have hne6 : (s.val == 6) = false := beq_false_of_ne (by omega)
      by_cases h9 : s.val < 9
      · simp only [h7, h9, h6, hne6, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        let idx : Fin nA := ⟨s.val - 7, by unfold ofSlotPresent3 at hs; simp [h7, h9] at hs; exact hs⟩
        let pA := sortedTupleOfPred MA idx
        have hc : 6 ≤ pA.val ∧ pA.val < 6 + k ∧ (pA.val - 6) % 3 = 0 := hA_info idx; have hiff := hA.2 idx
        have hge : decide (tA ≤ (pA.val - 6) / 3) = decide (cA.val ≤ s.val - 7) := decide_le_eq_of_lt_eq_3 hiff
        have hne : (pA.val == 1) = false ∧ (pA.val == 2) = false ∧ (pA.val == 3) = false ∧ (pA.val == 4) = false ∧ (pA.val == 5) = false :=
          ⟨beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega)⟩
        have hne1 : (pA.val - 6) % 3 ≠ 1 := (by omega); have hne2 : (pA.val - 6) % 3 ≠ 2 := by omega
        change ((pA.val == 4) || (pA.val == 5) || isALadGe3 k tA pA || isBPre3 k tB pA || isC3 k pA || (pA.val == 3)) = decide (cA.val ≤ s.val - 7)
        unfold isALadGe3 isBPre3 isBLadLt3 isC3 isCLadGe3
        simp [hc.1, hc.2.1, hc.2.2, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2, hge]
      · by_cases h11 : s.val < 11
        · simp only [h7, h9, h11, h6, hne6, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          let idx : Fin nB := ⟨s.val - 9, by unfold ofSlotPresent3 at hs; simp [h7, h9, h11] at hs; exact hs⟩
          let pB := sortedTupleOfPred MB idx
          have hc : 6 ≤ pB.val ∧ pB.val < 6 + k ∧ (pB.val - 6) % 3 = 1 := hB_info idx; have hiff : decide ((pB.val - 6) / 3 < tB) = decide (s.val - 9 < cB.val) := hB.2 idx
          have hne : (pB.val == 1) = false ∧ (pB.val == 2) = false ∧ (pB.val == 3) = false ∧ (pB.val == 4) = false ∧ (pB.val == 5) = false :=
            ⟨beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega)⟩
          have hne0 : (pB.val - 6) % 3 ≠ 0 := (by omega); have hne2 : (pB.val - 6) % 3 ≠ 2 := by omega
          change ((pB.val == 4) || (pB.val == 5) || isALadGe3 k tA pB || isBPre3 k tB pB || isC3 k pB || (pB.val == 3)) = decide (s.val - 9 < cB.val)
          unfold isALadGe3 isBPre3 isBLadLt3 isC3 isCLadGe3
          simp [hc.1, hc.2.1, hc.2.2, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2, hiff]
        · simp only [h7, h9, h11, h6, hne6, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          let idx : Fin nC := ⟨s.val - 11, by unfold ofSlotPresent3 at hs; simp [h7, h9, h11] at hs; exact hs⟩
          let pC := sortedTupleOfPred MC idx
          have hc : 6 ≤ pC.val ∧ pC.val < 6 + k ∧ (pC.val - 6) % 3 = 2 := hC_info idx
          change ((pC.val == 4) || (pC.val == 5) || isALadGe3 k tA pC || isBPre3 k tB pC || isC3 k pC || (pC.val == 3)) = true
          unfold isC3 isCLadGe3; simp [hc.1, hc.2.1, hc.2.2]
  have hStepB : ∀ (tA tB tC : Nat) (Y : Fin (6 + k + 1) → Bool),
      (∀ p, Y p = (isZRem3 k tA p || isBPre3 k tB p)) →
      tC = tA →
      isSeparating M' hP Y = false := by
    intro tA tB tC Y hY hCeq; subst tC
    have hA := bool_prefix_le2_3 nA hA_le2 (fun i => decide (((sortedTupleOfPred MA i).val - 6) / 3 < tA)) (fun a b hab hb => by simp only [decide_eq_true_eq] at *; have := sortedTupleOfPred_strictMono MA a b hab; omega)
    have hB := bool_prefix_le2_3 nB hB_le2 (fun i => decide (((sortedTupleOfPred MB i).val - 6) / 3 < tB)) (fun a b hab hb => by simp only [decide_eq_true_eq] at *; have := sortedTupleOfPred_strictMono MB a b hab; omega)
    have hC := bool_prefix_le2_3 nC hC_le2 (fun i => decide (((sortedTupleOfPred MC i).val - 6) / 3 < tA)) (fun a b hab hb => by simp only [decide_eq_true_eq] at *; have := sortedTupleOfPred_strictMono MC a b hab; omega)
    let cA : Fin 3 := ⟨_, hA.1⟩; let cB : Fin 3 := ⟨_, hB.1⟩; let cC : Fin 3 := ⟨_, hC.1⟩
    apply hnoSep_pat Y _ _ (allFin_eq_true_iff.mp (allFin_eq_true_iff.mp (allFin_eq_true_iff.mp hstepBOk cA) cB) cC)
    intro s hs; rw [hY]; dsimp only [slotParty]
    by_cases h7 : s.val < 7
    · simp only [h7, ↓reduceDIte]; unfold liftBaseParty isZRem3 isALadGe3 isBPre3 isBLadLt3 isCLadGe3
      by_cases h6 : s.val < 6
      · simp only [h6, ↓reduceDIte, ↓reduceIte]
        rcases s with ⟨sv, hsv⟩; dsimp only at h6 ⊢; match sv with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | m + 6 => omega
      · have hs6 : s.val = 6 := (by omega); simp [hs6] <;> omega
    · have h6 : ¬ (s.val < 6) := (by omega); have hne6 : (s.val == 6) = false := beq_false_of_ne (by omega)
      by_cases h9 : s.val < 9
      · simp only [h7, h9, h6, hne6, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        let idx : Fin nA := ⟨s.val - 7, by unfold ofSlotPresent3 at hs; simp [h7, h9] at hs; exact hs⟩
        let pA := sortedTupleOfPred MA idx
        have hc : 6 ≤ pA.val ∧ pA.val < 6 + k ∧ (pA.val - 6) % 3 = 0 := hA_info idx; have hiff := hA.2 idx
        have hge : decide (tA ≤ (pA.val - 6) / 3) = decide (cA.val ≤ s.val - 7) := decide_le_eq_of_lt_eq_3 hiff
        have hne : (pA.val == 1) = false ∧ (pA.val == 4) = false ∧ (pA.val == 5) = false :=
          ⟨beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega)⟩
        have hne1 : (pA.val - 6) % 3 ≠ 1 := (by omega); have hne2 : (pA.val - 6) % 3 ≠ 2 := by omega
        change (isZRem3 k tA pA || isBPre3 k tB pA) = decide (cA.val ≤ s.val - 7)
        unfold isZRem3 isALadGe3 isBPre3 isBLadLt3 isCLadGe3
        simp [hc.1, hc.2.1, hc.2.2, hne.1, hne.2.1, hne.2.2, hge]
      · by_cases h11 : s.val < 11
        · simp only [h7, h9, h11, h6, hne6, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          let idx : Fin nB := ⟨s.val - 9, by unfold ofSlotPresent3 at hs; simp [h7, h9, h11] at hs; exact hs⟩
          let pB := sortedTupleOfPred MB idx
          have hc : 6 ≤ pB.val ∧ pB.val < 6 + k ∧ (pB.val - 6) % 3 = 1 := hB_info idx; have hiff : decide ((pB.val - 6) / 3 < tB) = decide (s.val - 9 < cB.val) := hB.2 idx
          have hne : (pB.val == 1) = false ∧ (pB.val == 4) = false ∧ (pB.val == 5) = false :=
            ⟨beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega)⟩
          have hne0 : (pB.val - 6) % 3 ≠ 0 := (by omega); have hne2 : (pB.val - 6) % 3 ≠ 2 := by omega
          change (isZRem3 k tA pB || isBPre3 k tB pB) = decide (s.val - 9 < cB.val)
          unfold isZRem3 isALadGe3 isBPre3 isBLadLt3 isCLadGe3
          simp [hc.1, hc.2.1, hc.2.2, hne.1, hne.2.1, hne.2.2, hiff]
        · simp only [h7, h9, h11, h6, hne6, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          let idx : Fin nC := ⟨s.val - 11, by unfold ofSlotPresent3 at hs; simp [h7, h9, h11] at hs; exact hs⟩
          let pC := sortedTupleOfPred MC idx
          have hc : 6 ≤ pC.val ∧ pC.val < 6 + k ∧ (pC.val - 6) % 3 = 2 := hC_info idx; have hiff := hC.2 idx
          have hge : decide (tA ≤ (pC.val - 6) / 3) = decide (cC.val ≤ s.val - 11) := decide_le_eq_of_lt_eq_3 hiff
          have hne : (pC.val == 1) = false ∧ (pC.val == 4) = false ∧ (pC.val == 5) = false :=
            ⟨beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega)⟩
          have hne0 : (pC.val - 6) % 3 ≠ 0 := (by omega); have hne1 : (pC.val - 6) % 3 ≠ 1 := by omega
          change (isZRem3 k tA pC || isBPre3 k tB pC) = decide (cC.val ≤ s.val - 11)
          unfold isZRem3 isALadGe3 isBPre3 isBLadLt3 isCLadGe3
          simp [hc.1, hc.2.1, hc.2.2, hne.1, hne.2.1, hne.2.2, hge]
  have hStepC : ∀ (tB tC : Nat) (Y : Fin (6 + k + 1) → Bool),
      (∀ p, Y p = ((p.val == 4) || (p.val == 5) || isA3 k p || isBPre3 k tB p || isCLadGe3 k tC p || (p.val == 3))) →
      isSeparating M' hP Y = false := by
    intro tB tC Y hY
    have hB := bool_prefix_le2_3 nB hB_le2 (fun i => decide (((sortedTupleOfPred MB i).val - 6) / 3 < tB)) (fun a b hab hb => by simp only [decide_eq_true_eq] at *; have := sortedTupleOfPred_strictMono MB a b hab; omega)
    have hC := bool_prefix_le2_3 nC hC_le2 (fun i => decide (((sortedTupleOfPred MC i).val - 6) / 3 < tC)) (fun a b hab hb => by simp only [decide_eq_true_eq] at *; have := sortedTupleOfPred_strictMono MC a b hab; omega)
    let cB : Fin 3 := ⟨_, hB.1⟩; let cC : Fin 3 := ⟨_, hC.1⟩
    apply hnoSep_pat Y _ _ (allFin_eq_true_iff.mp (allFin_eq_true_iff.mp hstepCOk cB) cC)
    intro s hs; rw [hY]; dsimp only [slotParty]
    by_cases h7 : s.val < 7
    · simp only [h7, ↓reduceDIte]; unfold liftBaseParty isA3 isALadGe3 isBPre3 isBLadLt3 isCLadGe3
      by_cases h6 : s.val < 6
      · simp only [h6, ↓reduceDIte, ↓reduceIte]
        rcases s with ⟨sv, hsv⟩; dsimp only at h6 ⊢; match sv with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | m + 6 => omega
      · have hs6 : s.val = 6 := (by omega); simp [hs6] <;> omega
    · have h6 : ¬ (s.val < 6) := (by omega); have hne6 : (s.val == 6) = false := beq_false_of_ne (by omega)
      by_cases h9 : s.val < 9
      · simp only [h7, h9, h6, hne6, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        let idx : Fin nA := ⟨s.val - 7, by unfold ofSlotPresent3 at hs; simp [h7, h9] at hs; exact hs⟩
        let pA := sortedTupleOfPred MA idx
        have hc : 6 ≤ pA.val ∧ pA.val < 6 + k ∧ (pA.val - 6) % 3 = 0 := hA_info idx
        change ((pA.val == 4) || (pA.val == 5) || isA3 k pA || isBPre3 k tB pA || isCLadGe3 k tC pA || (pA.val == 3)) = true
        unfold isA3 isALadGe3; simp [hc.1, hc.2.1, hc.2.2]
      · by_cases h11 : s.val < 11
        · simp only [h7, h9, h11, h6, hne6, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          let idx : Fin nB := ⟨s.val - 9, by unfold ofSlotPresent3 at hs; simp [h7, h9, h11] at hs; exact hs⟩
          let pB := sortedTupleOfPred MB idx
          have hc : 6 ≤ pB.val ∧ pB.val < 6 + k ∧ (pB.val - 6) % 3 = 1 := hB_info idx; have hiff : decide ((pB.val - 6) / 3 < tB) = decide (s.val - 9 < cB.val) := hB.2 idx
          have hne : (pB.val == 0) = false ∧ (pB.val == 1) = false ∧ (pB.val == 3) = false ∧ (pB.val == 4) = false ∧ (pB.val == 5) = false :=
            ⟨beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega)⟩
          have hne0 : (pB.val - 6) % 3 ≠ 0 := (by omega); have hne2 : (pB.val - 6) % 3 ≠ 2 := by omega
          change ((pB.val == 4) || (pB.val == 5) || isA3 k pB || isBPre3 k tB pB || isCLadGe3 k tC pB || (pB.val == 3)) = decide (s.val - 9 < cB.val)
          unfold isA3 isALadGe3 isBPre3 isBLadLt3 isCLadGe3
          simp [hc.1, hc.2.1, hc.2.2, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2, hiff]
        · simp only [h7, h9, h11, h6, hne6, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          let idx : Fin nC := ⟨s.val - 11, by unfold ofSlotPresent3 at hs; simp [h7, h9, h11] at hs; exact hs⟩
          let pC := sortedTupleOfPred MC idx
          have hc : 6 ≤ pC.val ∧ pC.val < 6 + k ∧ (pC.val - 6) % 3 = 2 := hC_info idx; have hiff := hC.2 idx
          have hge : decide (tC ≤ (pC.val - 6) / 3) = decide (cC.val ≤ s.val - 11) := decide_le_eq_of_lt_eq_3 hiff
          have hne : (pC.val == 0) = false ∧ (pC.val == 1) = false ∧ (pC.val == 3) = false ∧ (pC.val == 4) = false ∧ (pC.val == 5) = false :=
            ⟨beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega)⟩
          have hne0 : (pC.val - 6) % 3 ≠ 0 := (by omega); have hne1 : (pC.val - 6) % 3 ≠ 1 := by omega
          change ((pC.val == 4) || (pC.val == 5) || isA3 k pC || isBPre3 k tB pC || isCLadGe3 k tC pC || (pC.val == 3)) = decide (cC.val ≤ s.val - 11)
          unfold isA3 isALadGe3 isBPre3 isBLadLt3 isCLadGe3
          simp [hc.1, hc.2.1, hc.2.2, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2, hge]
  refine ⟨hP, hslot_mem hSlot hact_h, ?_, fun hq => by dsimp only [hP, slotParty]; simp [hq]⟩
  intro e he
  unfold termsL3 termsR3 at he; simp only [List.mem_append, mem_listOfFin_iff3] at he
  rcases he with (((⟨i, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩) | (((⟨j, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
  · apply hnoSep_pat (sub3BaseL k i) (fun s => basePattern3 ⟨i.val, by omega⟩ (ofSlotRole3 s))
    · intro s hs; rw [hBaseL_role, hslot_role s hs]; unfold basePattern3; simp [i.isLt]
    · exact allFin_eq_true_iff.mp hbaseOk ⟨i.val, by omega⟩
  · exact hStepA (t.val + 1) t.val (sub3StepAL k t) (fun _ => rfl)
  · exact hStepB (t.val + 1) (t.val + 1) (t.val + 1) (sub3StepBL k t) (fun _ => rfl) rfl
  · exact hStepC t.val (t.val + 1) (sub3StepCL k t) (fun _ => rfl)
  · apply hnoSep_pat (sub3BaseR k j) (fun s => basePattern3 ⟨j.val + 10, by omega⟩ (ofSlotRole3 s))
    · intro s hs; rw [hBaseR_role, hslot_role s hs]; unfold basePattern3
      have hnot10 : ¬ (j.val + 10 < 10) := by omega
      simp only [hnot10, ↓reduceDIte]
      exact congrArg (fun x => baseRole3R x _) (Fin.ext (by dsimp; omega))
    · exact allFin_eq_true_iff.mp hbaseOk ⟨j.val + 10, by omega⟩
  · exact hStepA t.val t.val (sub3StepAR k t) (fun _ => rfl)
  · exact hStepB (t.val + 1) t.val (t.val + 1) (sub3StepBR k t) (fun _ => rfl) rfl
  · exact hStepC t.val t.val (sub3StepCR k t) (fun _ => rfl)

end HECK24

end

end Papers.hec_ladder_facets
