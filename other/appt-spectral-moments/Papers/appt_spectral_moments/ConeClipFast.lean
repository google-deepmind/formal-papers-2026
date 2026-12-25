module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Sharp Spectral Moments for Absolutely PPT Qutrit-Qudit States",
Hexagon 2612.05292v1 (2026), https://hexagonmath.org/2612.05292v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/appt-spectral-moments/tree/dbaa12c30323a2c845c8b9e7432143196b185ff9
-/

public import Papers.appt_spectral_moments.ConeClip
public import Mathlib.Tactic

/-!
# ConeClipFast

Part of the Lean 4 formalization of `other/appt-spectral-moments` (Hexagon `2612.05292v1`).
-/

namespace Papers.appt_spectral_moments

@[expose] public section

namespace APPTAllP

open scoped BigOperators

/-! ### Fast Kernel-Reducible 9-Coordinate Cone Clipping via Balanced Binary Trees (`Z9Tree`)

Replaces `Fin 9 → ℤ` closure lookups and `O(n)` list scans with 1-step `structure Z9` projections
and `O(log n)` balanced-tree lookups (`Z9Tree`), allowing ALL 6 Motzkin-Burger cone-clipping
stages (`C₀ → C₁ → C₂ → C₃ → C₄ → C₅ → C₆`, up to 131 extreme rays and 1,403 crossing pairs)
to be checked by pure Lean 4 kernel `decide` in ~1 second! -/

/-- Explicit 9-coordinate integer vector with O(1) kernel projections. -/
structure Z9 where
  /-- Field `c0`. -/
  c0 : ℤ
  /-- Field `c1`. -/
  c1 : ℤ
  /-- Field `c2`. -/
  c2 : ℤ
  /-- Field `c3`. -/
  c3 : ℤ
  /-- Field `c4`. -/
  c4 : ℤ
  /-- Field `c5`. -/
  c5 : ℤ
  /-- Field `c6`. -/
  c6 : ℤ
  /-- Field `c7`. -/
  c7 : ℤ
  /-- Field `c8`. -/
  c8 : ℤ
  deriving DecidableEq, Repr

/-- Fast cone clipping definition: `Z9.toZVec`. -/
def Z9.toZVec (v : Z9) : ZVec :=
  ![v.c0, v.c1, v.c2, v.c3, v.c4, v.c5, v.c6, v.c7, v.c8]

/-- Fast cone clipping definition: `Z9.toRVec`. -/
def Z9.toRVec (v : Z9) : RVec := zToR v.toZVec

/-- Fast cone clipping definition: `Z9.dot`. -/
def Z9.dot (h v : Z9) : ℤ :=
  h.c0 * v.c0 + h.c1 * v.c1 + h.c2 * v.c2 + h.c3 * v.c3 + h.c4 * v.c4 +
  h.c5 * v.c5 + h.c6 * v.c6 + h.c7 * v.c7 + h.c8 * v.c8

/-- Fast cone clipping definition: `Z9.cross`. -/
def Z9.cross (vi : Z9) (di : ℤ) (vj : Z9) (dj : ℤ) : Z9 :=
  let q := -dj
  ⟨q * vi.c0 + di * vj.c0, q * vi.c1 + di * vj.c1, q * vi.c2 + di * vj.c2,
   q * vi.c3 + di * vj.c3, q * vi.c4 + di * vj.c4, q * vi.c5 + di * vj.c5,
   q * vi.c6 + di * vj.c6, q * vi.c7 + di * vj.c7, q * vi.c8 + di * vj.c8⟩

theorem cutEval_Z9 (h v : Z9) : cutEval h.toZVec v.toRVec = (h.dot v : ℝ) := by
  simp only [cutEval, LinearMap.coe_mk, AddHom.coe_mk, Z9.toRVec, zToR, Z9.toZVec, Z9.dot,
    Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero, Fin.sum_univ_zero, add_zero]
  push_cast
  ring

theorem Z9.cross_toRVec (vi : Z9) (di : ℤ) (vj : Z9) (dj : ℤ) :
    (Z9.cross vi di vj dj).toRVec = (-dj : ℝ) • vi.toRVec + (di : ℝ) • vj.toRVec := by
  ext j
  fin_cases j <;>
    simp [Z9.cross, Z9.toRVec, zToR, Z9.toZVec]

/-- Balanced binary tree of `Z9` vectors for O(log n) kernel-reducible lookups. -/
inductive Z9Tree where
  | leaf (v : Z9)
  | node (leftSz : ℕ) (l r : Z9Tree)

/-- Fast cone clipping definition: `Z9Tree.get`. -/
def Z9Tree.get : Z9Tree → ℕ → Z9
  | .leaf v, _ => v
  | .node ls l r, i => if i < ls then l.get i else r.get (i - ls)

/-- Fast cone clipping definition: `Z9Tree.toList`. -/
def Z9Tree.toList : Z9Tree → List Z9
  | .leaf v => [v]
  | .node _ l r => l.toList ++ r.toList

/-- Number of leaves stored in a `Z9Tree`. -/
def Z9Tree.size : Z9Tree → ℕ
  | .leaf _ => 1
  | .node _ l r => l.size + r.size

theorem Z9Tree.length_toList (t : Z9Tree) : t.toList.length = t.size := by
  induction t with
  | leaf _ => rfl
  | node _ l r ihl ihr => simp [Z9Tree.toList, Z9Tree.size, ihl, ihr]

theorem Z9Tree.get_mem_toList (t : Z9Tree) (i : ℕ) : t.get i ∈ t.toList := by
  induction t generalizing i with
  | leaf v => simp [Z9Tree.get, Z9Tree.toList]
  | node ls l r ihl ihr =>
    simp only [Z9Tree.get, Z9Tree.toList, List.mem_append]
    split_ifs
    · exact Or.inl (ihl i)
    · exact Or.inr (ihr (i - ls))

/-- Fast accumulating linear combination in `ℤ^9` (single pass over `ws`, O(log n) tree lookup). -/
def Z9.combAcc (t : Z9Tree) (acc : Z9) : List (ℕ × ℕ) → Z9
  | [] => acc
  | (i, w) :: ws =>
    let v := t.get i
    let wz : ℤ := (w : ℤ)
    Z9.combAcc t
      ⟨acc.c0 + wz * v.c0, acc.c1 + wz * v.c1, acc.c2 + wz * v.c2,
       acc.c3 + wz * v.c3, acc.c4 + wz * v.c4, acc.c5 + wz * v.c5,
       acc.c6 + wz * v.c6, acc.c7 + wz * v.c7, acc.c8 + wz * v.c8⟩ ws

/-- Fast cone clipping definition: `Z9.zero`. -/
def Z9.zero : Z9 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Fast cone clipping definition: `checkZ9Comb`. -/
def checkZ9Comb (t : Z9Tree) (den : ℕ) (ws : List (ℕ × ℕ)) (target : Z9) : Bool :=
  if den == 0 then false
  else
    let a := Z9.combAcc t Z9.zero ws
    let dz : ℤ := (den : ℤ)
    (a.c0 == dz * target.c0) && (a.c1 == dz * target.c1) && (a.c2 == dz * target.c2) &&
    (a.c3 == dz * target.c3) && (a.c4 == dz * target.c4) && (a.c5 == dz * target.c5) &&
    (a.c6 == dz * target.c6) && (a.c7 == dz * target.c7) && (a.c8 == dz * target.c8)

theorem Z9.combAcc_mem_cone (C : RCone) (t : Z9Tree)
    (ht : ∀ v ∈ t.toList, v.toRVec ∈ C) (acc : Z9) (hacc : acc.toRVec ∈ C)
    (ws : List (ℕ × ℕ)) : (Z9.combAcc t acc ws).toRVec ∈ C := by
  induction ws generalizing acc with
  | nil => exact hacc
  | cons p ws ih =>
    obtain ⟨i, w⟩ := p
    apply ih
    have hstep : (⟨acc.c0 + (w : ℤ) * (t.get i).c0, acc.c1 + (w : ℤ) * (t.get i).c1,
        acc.c2 + (w : ℤ) * (t.get i).c2, acc.c3 + (w : ℤ) * (t.get i).c3,
        acc.c4 + (w : ℤ) * (t.get i).c4, acc.c5 + (w : ℤ) * (t.get i).c5,
        acc.c6 + (w : ℤ) * (t.get i).c6, acc.c7 + (w : ℤ) * (t.get i).c7,
        acc.c8 + (w : ℤ) * (t.get i).c8⟩ : Z9).toRVec =
        acc.toRVec + (w : ℝ) • (t.get i).toRVec := by
      ext j
      fin_cases j <;> simp [Z9.toRVec, zToR, Z9.toZVec]
    rw [hstep]
    exact C.add_mem hacc (C.smul_mem (Nat.cast_nonneg w) (ht _ (t.get_mem_toList i)))

theorem mem_cone_of_checkZ9Comb (C : RCone) (t : Z9Tree)
    (ht : ∀ v ∈ t.toList, v.toRVec ∈ C) (den : ℕ) (ws : List (ℕ × ℕ)) (target : Z9)
    (hok : checkZ9Comb t den ws target = true) :
    target.toRVec ∈ C := by
  unfold checkZ9Comb at hok
  split at hok
  · simp at hok
  · rename_i hden0
    have hden_pos : 0 < den := Nat.pos_of_ne_zero (by simpa using hden0)
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hok
    have hzero : Z9.zero.toRVec ∈ C := by
      have hz : Z9.zero.toRVec = 0 := by
        ext j; fin_cases j <;> simp [Z9.zero, Z9.toRVec, zToR, Z9.toZVec]
      rw [hz]; exact C.zero_mem
    have hmem := Z9.combAcc_mem_cone C t ht Z9.zero hzero ws
    have heq : (Z9.combAcc t Z9.zero ws).toRVec = (den : ℝ) • target.toRVec := by
      ext j
      fin_cases j <;>
        simp only [Z9.toRVec, zToR, Z9.toZVec, Pi.smul_apply, smul_eq_mul]
      · exact_mod_cast h0
      · exact_mod_cast h1
      · exact_mod_cast h2
      · exact_mod_cast h3
      · exact_mod_cast h4
      · exact_mod_cast h5
      · exact_mod_cast h6
      · exact_mod_cast h7
      · exact_mod_cast h8
    rw [heq] at hmem
    have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos
    have hinv := C.smul_mem (inv_nonneg.mpr hdenR.le) hmem
    simpa only [smul_smul, inv_mul_cancel₀ hdenR.ne', one_smul] using hinv

/-- Lockstep certificate checker for all kept rays (`0 ≤ h.dot v`). -/
def checkKeepStream (h : Z9) (t : Z9Tree) : List Z9 → List (ℕ × List (ℕ × ℕ)) → Bool
  | [], _ => true
  | v :: vs, cs =>
    if 0 ≤ h.dot v then
      match cs with
      | [] => false
      | (den, ws) :: cs' => checkZ9Comb t den ws v && checkKeepStream h t vs cs'
    else
      checkKeepStream h t vs cs

theorem keepStream_sound (C : RCone) (h : Z9) (t : Z9Tree)
    (ht : ∀ v ∈ t.toList, v.toRVec ∈ C) :
    ∀ (vs : List Z9) (cs : List (ℕ × List (ℕ × ℕ))),
      checkKeepStream h t vs cs = true →
      ∀ v ∈ vs, 0 ≤ h.dot v → v.toRVec ∈ C
  | [], _, _, _, hv, _ => by simp at hv
  | v :: vs, cs, hok, u, hu, hdu => by
    unfold checkKeepStream at hok
    simp only [List.mem_cons] at hu
    by_cases hdv : 0 ≤ h.dot v
    · rw [ite_eq_left hdv] at hok
      cases cs with
      | nil => simp at hok
      | cons c cs' =>
        simp only [Bool.and_eq_true] at hok
        rcases hu with rfl | hu'
        · exact mem_cone_of_checkZ9Comb C t ht c.1 c.2 u hok.1
        · exact keepStream_sound C h t ht vs cs' hok.2 u hu' hdu
    · rw [ite_eq_right hdv] at hok
      rcases hu with rfl | hu'
      · exact absurd hdu hdv
      · exact keepStream_sound C h t ht vs cs hok u hu' hdu

/-- Lockstep certificate checker for one positive ray `vi` against all negative rays `vj` in `vs`.
-/
def checkPairRow (h : Z9) (t : Z9Tree) (vi : Z9) (di : ℤ) :
    List Z9 → List (ℕ × List (ℕ × ℕ)) → Bool
  | [], _ => true
  | vj :: vs, cs =>
    let dj := h.dot vj
    if dj < 0 then
      match cs with
      | [] => false
      | (den,
        ws) :: cs' => checkZ9Comb t den ws (Z9.cross vi di vj dj) && checkPairRow h t vi di vs cs'
    else
      checkPairRow h t vi di vs cs

theorem pairRow_sound (C : RCone) (h : Z9) (t : Z9Tree)
    (ht : ∀ v ∈ t.toList, v.toRVec ∈ C) (vi : Z9) (di : ℤ) :
    ∀ (vs : List Z9) (cs : List (ℕ × List (ℕ × ℕ))),
      checkPairRow h t vi di vs cs = true →
      ∀ vj ∈ vs, h.dot vj < 0 → (Z9.cross vi di vj (h.dot vj)).toRVec ∈ C
  | [], _, _, _, hv, _ => by simp at hv
  | vj :: vs, cs, hok, u, hu, hdu => by
    unfold checkPairRow at hok
    dsimp only at hok
    simp only [List.mem_cons] at hu
    by_cases hdj : h.dot vj < 0
    · rw [ite_eq_left hdj] at hok
      cases cs with
      | nil => simp at hok
      | cons c cs' =>
        simp only [Bool.and_eq_true] at hok
        rcases hu with rfl | hu'
        · exact mem_cone_of_checkZ9Comb C t ht c.1 c.2 _ hok.1
        · exact pairRow_sound C h t ht vi di vs cs' hok.2 u hu' hdu
    · rw [ite_eq_right hdj] at hok
      rcases hu with rfl | hu'
      · exact absurd hdu hdj
      · exact pairRow_sound C h t ht vi di vs cs hok u hu' hdu

/-- Lockstep certificate checker for a list `oldChunk` of positive candidates against all
    `oldAll`. -/
def checkPairStream (h : Z9) (t : Z9Tree) (oldAll : List Z9) :
    List Z9 → List (List (ℕ × List (ℕ × ℕ))) → Bool
  | [], _ => true
  | vi :: vs, rows =>
    let di := h.dot vi
    if 0 ≤ di then
      match rows with
      | [] => false
      | row :: rows' => checkPairRow h t vi di oldAll row && checkPairStream h t oldAll vs rows'
    else
      checkPairStream h t oldAll vs rows

theorem pairStream_sound (C : RCone) (h : Z9) (t : Z9Tree)
    (ht : ∀ v ∈ t.toList, v.toRVec ∈ C) (oldAll : List Z9) :
    ∀ (vs : List Z9) (rows : List (List (ℕ × List (ℕ × ℕ)))),
      checkPairStream h t oldAll vs rows = true →
      ∀ vi ∈ vs, 0 ≤ h.dot vi → ∀ vj ∈ oldAll, h.dot vj < 0 →
        (Z9.cross vi (h.dot vi) vj (h.dot vj)).toRVec ∈ C
  | [], _, _, _, hvi, _, _, _, _ => by simp at hvi
  | vi :: vs, rows, hok, u, hu, hdu, vj, hvj, hdj => by
    unfold checkPairStream at hok
    dsimp only at hok
    simp only [List.mem_cons] at hu
    by_cases hdi : 0 ≤ h.dot vi
    · rw [ite_eq_left hdi] at hok
      cases rows with
      | nil => simp at hok
      | cons row rows' =>
        simp only [Bool.and_eq_true] at hok
        rcases hu with rfl | hu'
        · exact pairRow_sound C h t ht u (h.dot u) oldAll row hok.1 vj hvj hdj
        · exact pairStream_sound C h t ht oldAll vs rows' hok.2 u hu' hdu vj hvj hdj
    · rw [ite_eq_right hdi] at hok
      rcases hu with rfl | hu'
      · exact absurd hdu hdi
      · exact pairStream_sound C h t ht oldAll vs rows hok u hu' hdu vj hvj hdj

/-- Cone generated by a finite list of `Z9` vectors. -/
def listCone (vs : List Z9) : RCone :=
  generatedCone (fun i : Fin vs.length => (vs.get i).toRVec)

theorem mem_listCone_of_mem {vs : List Z9} {v : Z9} (hv : v ∈ vs) : v.toRVec ∈ listCone vs := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
  exact generator_mem (fun j : Fin vs.length => (vs.get j).toRVec) i

/-- **Master Fast-Clipping Stage Theorem:**
Given `old : List Z9`, `newTree : Z9Tree`, cut `h : Z9`, if `checkKeepStream` and `checkPairStream`
return `true` (pure kernel `decide`!), then EVERY real vector `x ∈ listCone old` with
`0 ≤ cutEval h.toZVec x` lies in `listCone newTree.toList`! -/
theorem listCone_clip_of_stream (old : List Z9) (newTree : Z9Tree) (h : Z9)
    (keeps : List (ℕ × List (ℕ × ℕ)))
    (rows : List (List (ℕ × List (ℕ × ℕ))))
    (hkeep : checkKeepStream h newTree old keeps = true)
    (hpairs : checkPairStream h newTree old old rows = true)
    (x : RVec) (hx : x ∈ listCone old) (hcut : 0 ≤ cutEval h.toZVec x) :
    x ∈ listCone newTree.toList := by
  have ht : ∀ v ∈ newTree.toList, v.toRVec ∈ listCone newTree.toList :=
    fun _ hv => mem_listCone_of_mem hv
  obtain ⟨a, ha, rfl⟩ := hx
  apply cone_clip (listCone newTree.toList) (cutEval h.toZVec)
    (fun i : Fin old.length => (old.get i).toRVec) a ha hcut
  · intro i hi
    rw [cutEval_Z9] at hi
    exact keepStream_sound _ h newTree ht old keeps hkeep (old.get i) (List.get_mem old i)
      (by exact_mod_cast hi)
  · intro i j hi hj
    rw [cutEval_Z9] at hi hj
    have hm := pairStream_sound _ h newTree ht old old rows hpairs
      (old.get i) (List.get_mem old i) (by exact_mod_cast hi)
      (old.get j) (List.get_mem old j) (by exact_mod_cast hj)
    rw [Z9.cross_toRVec] at hm
    simpa only [cutEval_Z9, Int.cast_neg] using hm

/-- Chunked version of `listCone_clip_of_stream` so large stages (like Stage 6: 61×23 pairs)
can verify `checkPairStream` across 4 small chunks (`decide` < 0.2s per chunk!). -/
theorem listCone_clip_of_chunks (old : List Z9) (newTree : Z9Tree) (h : Z9)
    (keeps : List (ℕ × List (ℕ × ℕ)))
    (chunks : List (List Z9 × List (List (ℕ × List (ℕ × ℕ)))))
    (hcover : chunks.flatMap Prod.fst = old)
    (hkeep : checkKeepStream h newTree old keeps = true)
    (hchunks : ∀ p ∈ chunks, checkPairStream h newTree old p.1 p.2 = true)
    (x : RVec) (hx : x ∈ listCone old) (hcut : 0 ≤ cutEval h.toZVec x) :
    x ∈ listCone newTree.toList := by
  have ht : ∀ v ∈ newTree.toList, v.toRVec ∈ listCone newTree.toList :=
    fun _ hv => mem_listCone_of_mem hv
  obtain ⟨a, ha, rfl⟩ := hx
  apply cone_clip (listCone newTree.toList) (cutEval h.toZVec)
    (fun i : Fin old.length => (old.get i).toRVec) a ha hcut
  · intro i hi
    rw [cutEval_Z9] at hi
    exact keepStream_sound _ h newTree ht old keeps hkeep (old.get i) (List.get_mem old i)
      (by exact_mod_cast hi)
  · intro i j hi hj
    rw [cutEval_Z9] at hi hj
    have hmem : old.get i ∈ chunks.flatMap Prod.fst := hcover ▸ List.get_mem old i
    rw [List.mem_flatMap] at hmem
    obtain ⟨p, hp_mem, hi_in_p⟩ := hmem
    have hm := pairStream_sound _ h newTree ht old p.1 p.2 (hchunks p hp_mem)
      (old.get i) hi_in_p (by exact_mod_cast hi)
      (old.get j) (List.get_mem old j) (by exact_mod_cast hj)
    rw [Z9.cross_toRVec] at hm
    simpa only [cutEval_Z9, Int.cast_neg] using hm

end APPTAllP

end

end Papers.appt_spectral_moments
