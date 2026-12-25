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
# The `K_{2,4}` State Metric, Non-`l1` Embeddability, and Verified Transducer Cells

Defines:
  1. `phiK24 : Fin 6 → Fin 6 → Nat` (graph distance of `K_{2,4}` with bipartition `{0, 5} ⊔ {1, 2, 3, 4}`)
     and proves `phiK24Pseudometric : PseudometricSpace (Fin 6)` and `phiK24_not_weighted_hamming`
     (violation of the pentagonal inequality on the induced `K_{2,3}` subgraph `{0, 5} ⊔ {1, 2, 3}`).
  2. The `K_{2,4}` initializer `initK24` (16 entries), 2-ladder step cell `stepK24_2` (24 entries),
     3-ladder step cell `stepK24_3` (48 entries), and the shared `G_1` cap `capG1` (384 entries),
     with all-pairs contraction proofs verified in the pure Lean 4 kernel (`decide`, zero `native_decide`).
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

/-! ## 1. The `K_{2,4}` Graph Metric and Non-`l1` Embeddability -/

/-- Graph distance metric on `K_{2,4}` with bipartition `{0, 5} ⊔ {1, 2, 3, 4}`. -/
def phiK24 (s1 s2 : Fin 6) : Nat :=
  if s1 = s2 then 0
  else
    let side1 := (s1.val == 0) || (s1.val == 5)
    let side2 := (s2.val == 0) || (s2.val == 5)
    if side1 == side2 then 2 else 1

/-- Auxiliary definition `phiK24Pseudometric` in `K24Metric`. -/
def phiK24Pseudometric : PseudometricSpace (Fin 6) where
  phi := phiK24
  phi_self := by decide
  phi_symm := by decide
  phi_triangle := by decide

/-- Auxiliary definition `k24St0` in `K24Metric`. -/
def k24St0 : Fin 6 := ⟨0, by decide⟩
/-- Auxiliary definition `k24St1` in `K24Metric`. -/
def k24St1 : Fin 6 := ⟨1, by decide⟩
/-- Auxiliary definition `k24St2` in `K24Metric`. -/
def k24St2 : Fin 6 := ⟨2, by decide⟩
/-- Auxiliary definition `k24St3` in `K24Metric`. -/
def k24St3 : Fin 6 := ⟨3, by decide⟩
/-- Auxiliary definition `k24St4` in `K24Metric`. -/
def k24St4 : Fin 6 := ⟨4, by decide⟩
/-- Auxiliary definition `k24St5` in `K24Metric`. -/
def k24St5 : Fin 6 := ⟨5, by decide⟩

/-- Weighted Hamming distance induced on `Fin 6` by any `K`-bit interface `iota : Fin 6 → (Fin K → Bool)`. -/
def bitInterfaceDist6 {K : Nat} (w : Fin K → Nat) (iota : Fin 6 → (Fin K → Bool))
    (u v : Fin 6) : Nat :=
  sumFin K (fun k => w k * boolDist (iota u k) (iota v k))

/-- Every cut semimetric on 5 points `{0, 5} ⊔ {1, 2, 3}` satisfies the pentagonal inequality. -/
theorem cut_pentagonal_bool_k24 (c0 c1 c2 c3 c5 : Bool) :
    boolDist c0 c5 + boolDist c1 c2 + boolDist c2 c3 + boolDist c1 c3 ≤
      boolDist c0 c1 + boolDist c0 c2 + boolDist c0 c3 +
      boolDist c5 c1 + boolDist c5 c2 + boolDist c5 c3 := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c5 <;> decide

/-- Every weighted Hamming distance on `Fin 6` satisfies the pentagonal inequality on `{0, 5} ⊔ {1, 2, 3}`. -/
theorem bitInterfaceDist6_pentagonal {K : Nat} (w : Fin K → Nat) (iota : Fin 6 → (Fin K → Bool)) :
    bitInterfaceDist6 w iota k24St0 k24St5 +
      bitInterfaceDist6 w iota k24St1 k24St2 +
      bitInterfaceDist6 w iota k24St2 k24St3 +
      bitInterfaceDist6 w iota k24St1 k24St3 ≤
    bitInterfaceDist6 w iota k24St0 k24St1 +
      bitInterfaceDist6 w iota k24St0 k24St2 +
      bitInterfaceDist6 w iota k24St0 k24St3 +
      bitInterfaceDist6 w iota k24St5 k24St1 +
      bitInterfaceDist6 w iota k24St5 k24St2 +
      bitInterfaceDist6 w iota k24St5 k24St3 := by
  unfold bitInterfaceDist6
  induction K with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    have hprev := ih (fun i => w i.castSucc) (fun s i => iota s i.castSucc)
    have hcut := cut_pentagonal_bool_k24
      (iota k24St0 (Fin.last m)) (iota k24St1 (Fin.last m))
      (iota k24St2 (Fin.last m)) (iota k24St3 (Fin.last m)) (iota k24St5 (Fin.last m))
    have hmul := Nat.mul_le_mul_left (w (Fin.last m)) hcut
    simp only [Nat.mul_add] at hmul
    omega

/-- `phiK24` does not embed into weighted Hamming (`l1`) space at any positive scale. -/
theorem phiK24_not_weighted_hamming
    (K scale : Nat) (hscale : 0 < scale)
    (w : Fin K → Nat) (iota : Fin 6 → (Fin K → Bool))
    (hreal : ∀ u v : Fin 6, bitInterfaceDist6 w iota u v = scale * phiK24 u v) :
    False := by
  have hpent := bitInterfaceDist6_pentagonal w iota
  simp only [hreal] at hpent
  have hvals :
      phiK24 k24St0 k24St5 = 2 ∧ phiK24 k24St1 k24St2 = 2 ∧
      phiK24 k24St2 k24St3 = 2 ∧ phiK24 k24St1 k24St3 = 2 ∧
      phiK24 k24St0 k24St1 = 1 ∧ phiK24 k24St0 k24St2 = 1 ∧
      phiK24 k24St0 k24St3 = 1 ∧ phiK24 k24St5 k24St1 = 1 ∧
      phiK24 k24St5 k24St2 = 1 ∧ phiK24 k24St5 k24St3 = 1 := by decide
  rw [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1,
      hvals.2.2.2.2.1, hvals.2.2.2.2.2.1, hvals.2.2.2.2.2.2.1,
      hvals.2.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.2.2.2] at hpent
  omega

/-! ## 2. Initializer `initK24` (16 entries, 256 pairs) -/

/-- Auxiliary definition `initK24` in `K24Metric`. -/
def initK24 (x : Fin 16) : Fin 6 × Fin 4 :=
  match x.val with
  | 0 => (⟨5, by decide⟩, ⟨0, by decide⟩)
  | 1 => (⟨4, by decide⟩, ⟨0, by decide⟩)
  | 2 => (⟨3, by decide⟩, ⟨0, by decide⟩)
  | 3 => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | 4 => (⟨2, by decide⟩, ⟨0, by decide⟩)
  | 5 => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | 6 => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | 7 => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 8 => (⟨1, by decide⟩, ⟨0, by decide⟩)
  | 9 => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | 10 => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | 11 => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 12 => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | 13 => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 14 => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | _ => (⟨0, by decide⟩, ⟨3, by decide⟩)

theorem initK24_contraction :
    ∀ x1 x2 : Fin 16,
      phiK24 (initK24 x1).1 (initK24 x2).1 +
        hammingDistNat 2 (initK24 x1).2.val (initK24 x2).2.val ≤
      hammingDistNat 4 x1.val x2.val := by
  decide

/-! ## 3. Step Cell `stepK24Of2` (2-ladder: 24 entries, 576 pairs) -/

/-- Auxiliary definition `stepK24Of2` in `K24Metric`. -/
def stepK24Of2 (s : Fin 6) (u : Fin 4) : Fin 6 × Fin 4 :=
  match s.val, u.val with
  | 0, 0 => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | 0, 1 => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | 0, 2 => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | 0, _ => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | 1, 0 => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | 1, 1 => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | 1, 2 => (⟨0, by decide⟩, ⟨3, by decide⟩)
  | 1, _ => (⟨1, by decide⟩, ⟨3, by decide⟩)
  | 2, 0 => (⟨2, by decide⟩, ⟨0, by decide⟩)
  | 2, 1 => (⟨2, by decide⟩, ⟨2, by decide⟩)
  | 2, 2 => (⟨2, by decide⟩, ⟨2, by decide⟩)
  | 2, _ => (⟨5, by decide⟩, ⟨2, by decide⟩)
  | 3, 0 => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | 3, 1 => (⟨3, by decide⟩, ⟨2, by decide⟩)
  | 3, 2 => (⟨2, by decide⟩, ⟨2, by decide⟩)
  | 3, _ => (⟨5, by decide⟩, ⟨2, by decide⟩)
  | 4, 0 => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | 4, 1 => (⟨4, by decide⟩, ⟨2, by decide⟩)
  | 4, 2 => (⟨2, by decide⟩, ⟨2, by decide⟩)
  | 4, _ => (⟨5, by decide⟩, ⟨2, by decide⟩)
  | _, 0 => (⟨2, by decide⟩, ⟨2, by decide⟩)
  | _, 1 => (⟨5, by decide⟩, ⟨2, by decide⟩)
  | _, 2 => (⟨2, by decide⟩, ⟨3, by decide⟩)
  | _, _ => (⟨5, by decide⟩, ⟨3, by decide⟩)

theorem stepK24_2_contraction :
    ∀ (s1 s2 : Fin 6) (u1 u2 : Fin 4),
      phiK24 (stepK24Of2 s1 u1).1 (stepK24Of2 s2 u2).1 +
        hammingDistNat 2 (stepK24Of2 s1 u1).2.val (stepK24Of2 s2 u2).2.val ≤
      phiK24 s1 s2 + hammingDistNat 2 u1.val u2.val := by
  decide

/-! ## 4. Step Cell `stepK24Of3` (3-ladder: 48 entries, 2,304 pairs) -/

/-- Auxiliary definition `stepK24Of3` in `K24Metric`. -/
def stepK24Of3 (s : Fin 6) (u : Fin 8) : Fin 6 × Fin 8 :=
  match s.val, u.val with
  | 0, 0 => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | 0, 1 => (⟨0, by decide⟩, ⟨4, by decide⟩)
  | 0, 2 => (⟨0, by decide⟩, ⟨4, by decide⟩)
  | 0, 3 => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | 0, 4 => (⟨0, by decide⟩, ⟨4, by decide⟩)
  | 0, 5 => (⟨1, by decide⟩, ⟨4, by decide⟩)
  | 0, 6 => (⟨3, by decide⟩, ⟨4, by decide⟩)
  | 0, _ => (⟨5, by decide⟩, ⟨4, by decide⟩)
  | 1, 0 => (⟨0, by decide⟩, ⟨4, by decide⟩)
  | 1, 1 => (⟨0, by decide⟩, ⟨5, by decide⟩)
  | 1, 2 => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | 1, 3 => (⟨2, by decide⟩, ⟨5, by decide⟩)
  | 1, 4 => (⟨1, by decide⟩, ⟨4, by decide⟩)
  | 1, 5 => (⟨1, by decide⟩, ⟨5, by decide⟩)
  | 1, 6 => (⟨5, by decide⟩, ⟨4, by decide⟩)
  | 1, _ => (⟨5, by decide⟩, ⟨5, by decide⟩)
  | 2, 0 => (⟨2, by decide⟩, ⟨0, by decide⟩)
  | 2, 1 => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | 2, 2 => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | 2, 3 => (⟨2, by decide⟩, ⟨6, by decide⟩)
  | 2, 4 => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | 2, 5 => (⟨5, by decide⟩, ⟨4, by decide⟩)
  | 2, 6 => (⟨5, by decide⟩, ⟨4, by decide⟩)
  | 2, _ => (⟨5, by decide⟩, ⟨6, by decide⟩)
  | 3, 0 => (⟨0, by decide⟩, ⟨4, by decide⟩)
  | 3, 1 => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | 3, 2 => (⟨0, by decide⟩, ⟨6, by decide⟩)
  | 3, 3 => (⟨2, by decide⟩, ⟨6, by decide⟩)
  | 3, 4 => (⟨3, by decide⟩, ⟨4, by decide⟩)
  | 3, 5 => (⟨5, by decide⟩, ⟨4, by decide⟩)
  | 3, 6 => (⟨3, by decide⟩, ⟨6, by decide⟩)
  | 3, _ => (⟨5, by decide⟩, ⟨6, by decide⟩)
  | 4, 0 => (⟨0, by decide⟩, ⟨4, by decide⟩)
  | 4, 1 => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | 4, 2 => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | 4, 3 => (⟨2, by decide⟩, ⟨6, by decide⟩)
  | 4, 4 => (⟨4, by decide⟩, ⟨4, by decide⟩)
  | 4, 5 => (⟨5, by decide⟩, ⟨4, by decide⟩)
  | 4, 6 => (⟨5, by decide⟩, ⟨4, by decide⟩)
  | 4, _ => (⟨5, by decide⟩, ⟨6, by decide⟩)
  | _, 0 => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | _, 1 => (⟨2, by decide⟩, ⟨5, by decide⟩)
  | _, 2 => (⟨2, by decide⟩, ⟨6, by decide⟩)
  | _, 3 => (⟨2, by decide⟩, ⟨7, by decide⟩)
  | _, 4 => (⟨5, by decide⟩, ⟨4, by decide⟩)
  | _, 5 => (⟨5, by decide⟩, ⟨5, by decide⟩)
  | _, 6 => (⟨5, by decide⟩, ⟨6, by decide⟩)
  | _, _ => (⟨5, by decide⟩, ⟨7, by decide⟩)

theorem stepK24_3_contraction :
    ∀ (s1 s2 : Fin 6) (u1 u2 : Fin 8),
      phiK24 (stepK24Of3 s1 u1).1 (stepK24Of3 s2 u2).1 +
        hammingDistNat 3 (stepK24Of3 s1 u1).2.val (stepK24Of3 s2 u2).2.val ≤
      phiK24 s1 s2 + hammingDistNat 3 u1.val u2.val := by
  decide

/-! ## 5. Shared `G_1` Cap `capG1` (384 entries, all 147,456 pairs) -/

/-- Auxiliary definition `capG1Alpha` in `K24Metric`. -/
def capG1Alpha (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | _ => 1

/-- Auxiliary definition `capG1ValS0` in `K24Metric`. -/
def capG1ValS0 (x : Nat) : Nat :=
  (if x < 32 then (if x < 16 then (if x < 8 then (if x < 4 then (if x < 2 then (if x < 1 then 3 else 7) else (if x < 3 then 7 else 23)) else (if x < 6 then (if x < 5 then 7 else 23) else (if x < 7 then 23 else 31))) else (if x < 12 then (if x < 10 then (if x < 9 then 7 else 23) else (if x < 11 then 23 else 31)) else (if x < 14 then (if x < 13 then 39 else 55) else (if x < 15 then 55 else 63)))) else (if x < 24 then (if x < 20 then (if x < 18 then (if x < 17 then 195 else 199) else (if x < 19 then 199 else 135)) else (if x < 22 then (if x < 21 then 199 else 71) else (if x < 23 then 135 else 7))) else (if x < 28 then (if x < 26 then (if x < 25 then 199 else 71) else (if x < 27 then 135 else 7)) else (if x < 30 then (if x < 29 then 231 else 103) else (if x < 31 then 167 else 39))))) else (if x < 48 then (if x < 40 then (if x < 36 then (if x < 34 then (if x < 33 then 7 else 23) else (if x < 35 then 23 else 31)) else (if x < 38 then (if x < 37 then 23 else 21) else (if x < 39 then 21 else 29))) else (if x < 44 then (if x < 42 then (if x < 41 then 23 else 31) else (if x < 43 then 535 else 543)) else (if x < 46 then (if x < 45 then 7 else 23) else (if x < 47 then 23 else 31)))) else (if x < 56 then (if x < 52 then (if x < 50 then (if x < 49 then 199 else 135) else (if x < 51 then 71 else 7)) else (if x < 54 then (if x < 53 then 135 else 7) else (if x < 55 then 7 else 5))) else (if x < 60 then (if x < 58 then (if x < 57 then 135 else 7) else (if x < 59 then 7 else 23)) else (if x < 62 then (if x < 61 then 167 else 39) else (if x < 63 then 39 else 7))))))

/-- Auxiliary definition `capG1ValS1` in `K24Metric`. -/
def capG1ValS1 (x : Nat) : Nat :=
  (if x < 32 then (if x < 16 then (if x < 8 then (if x < 4 then (if x < 2 then (if x < 1 then 1 else 5) else (if x < 3 then 5 else 21)) else (if x < 6 then (if x < 5 then 5 else 21) else (if x < 7 then 7 else 23))) else (if x < 12 then (if x < 10 then (if x < 9 then 3 else 7) else (if x < 11 then 7 else 23)) else (if x < 14 then (if x < 13 then 7 else 23) else (if x < 15 then 39 else 55)))) else (if x < 24 then (if x < 20 then (if x < 18 then (if x < 17 then 131 else 135) else (if x < 19 then 135 else 7)) else (if x < 22 then (if x < 21 then 135 else 7) else (if x < 23 then 167 else 39))) else (if x < 28 then (if x < 26 then (if x < 25 then 135 else 7) else (if x < 27 then 167 else 39)) else (if x < 30 then (if x < 29 then 167 else 39) else (if x < 31 then 2215 else 2087))))) else (if x < 48 then (if x < 40 then (if x < 36 then (if x < 34 then (if x < 33 then 5 else 21) else (if x < 35 then 21 else 29)) else (if x < 38 then (if x < 37 then 7 else 23) else (if x < 39 then 23 else 21))) else (if x < 44 then (if x < 42 then (if x < 41 then 7 else 23) else (if x < 43 then 23 else 31)) else (if x < 46 then (if x < 45 then 23 else 23) else (if x < 47 then 7 else 23)))) else (if x < 56 then (if x < 52 then (if x < 50 then (if x < 49 then 135 else 7) else (if x < 51 then 7 else 23)) else (if x < 54 then (if x < 53 then 7 else 39) else (if x < 55 then 39 else 7))) else (if x < 60 then (if x < 58 then (if x < 57 then 7 else 7) else (if x < 59 then 39 else 7)) else (if x < 62 then (if x < 61 then 39 else 7) else (if x < 63 then 2087 else 2055))))))

/-- Auxiliary definition `capG1ValS2` in `K24Metric`. -/
def capG1ValS2 (x : Nat) : Nat :=
  (if x < 32 then (if x < 16 then (if x < 8 then (if x < 4 then (if x < 2 then (if x < 1 then 1 else 5) else (if x < 3 then 5 else 21)) else (if x < 6 then (if x < 5 then 3 else 7) else (if x < 7 then 7 else 23))) else (if x < 12 then (if x < 10 then (if x < 9 then 3 else 7) else (if x < 11 then 7 else 23)) else (if x < 14 then (if x < 13 then 7 else 39) else (if x < 15 then 39 else 55)))) else (if x < 24 then (if x < 20 then (if x < 18 then (if x < 17 then 67 else 71) else (if x < 19 then 71 else 7)) else (if x < 22 then (if x < 21 then 71 else 103) else (if x < 23 then 7 else 39))) else (if x < 28 then (if x < 26 then (if x < 25 then 71 else 103) else (if x < 27 then 7 else 39)) else (if x < 30 then (if x < 29 then 103 else 1127) else (if x < 31 then 39 else 1063))))) else (if x < 48 then (if x < 40 then (if x < 36 then (if x < 34 then (if x < 33 then 5 else 21) else (if x < 35 then 21 else 29)) else (if x < 38 then (if x < 37 then 7 else 23) else (if x < 39 then 23 else 31))) else (if x < 44 then (if x < 42 then (if x < 41 then 7 else 23) else (if x < 43 then 23 else 31)) else (if x < 46 then (if x < 45 then 7 else 7) else (if x < 47 then 7 else 23)))) else (if x < 56 then (if x < 52 then (if x < 50 then (if x < 49 then 71 else 7) else (if x < 51 then 7 else 5)) else (if x < 54 then (if x < 53 then 7 else 39) else (if x < 55 then 2055 else 7))) else (if x < 60 then (if x < 58 then (if x < 57 then 7 else 39) else (if x < 59 then 39 else 7)) else (if x < 62 then (if x < 61 then 39 else 1063) else (if x < 63 then 2087 else 39))))))

/-- Auxiliary definition `capG1ValS3` in `K24Metric`. -/
def capG1ValS3 (x : Nat) : Nat :=
  (if x < 32 then (if x < 16 then (if x < 8 then (if x < 4 then (if x < 2 then (if x < 1 then 2 else 6) else (if x < 3 then 6 else 22)) else (if x < 6 then (if x < 5 then 3 else 7) else (if x < 7 then 7 else 23))) else (if x < 12 then (if x < 10 then (if x < 9 then 6 else 22) else (if x < 11 then 22 else 30)) else (if x < 14 then (if x < 13 then 7 else 23) else (if x < 15 then 23 else 31)))) else (if x < 24 then (if x < 20 then (if x < 18 then (if x < 17 then 67 else 71) else (if x < 19 then 71 else 7)) else (if x < 22 then (if x < 21 then 71 else 103) else (if x < 23 then 7 else 71))) else (if x < 28 then (if x < 26 then (if x < 25 then 71 else 7) else (if x < 27 then 7 else 6)) else (if x < 30 then (if x < 29 then 103 else 39) else (if x < 31 then 39 else 7))))) else (if x < 48 then (if x < 40 then (if x < 36 then (if x < 34 then (if x < 33 then 6 else 22) else (if x < 35 then 22 else 30)) else (if x < 38 then (if x < 37 then 7 else 23) else (if x < 39 then 23 else 31))) else (if x < 44 then (if x < 42 then (if x < 41 then 22 else 30) else (if x < 43 then 534 else 542)) else (if x < 46 then (if x < 45 then 6 else 22) else (if x < 47 then 22 else 30)))) else (if x < 56 then (if x < 52 then (if x < 50 then (if x < 49 then 71 else 7) else (if x < 51 then 7 else 23)) else (if x < 54 then (if x < 53 then 7 else 39) else (if x < 55 then 7 else 7))) else (if x < 60 then (if x < 58 then (if x < 57 then 7 else 6) else (if x < 59 then 23 else 22)) else (if x < 62 then (if x < 61 then 39 else 38) else (if x < 63 then 7 else 6))))))

/-- Auxiliary definition `capG1ValS4` in `K24Metric`. -/
def capG1ValS4 (x : Nat) : Nat :=
  (if x < 32 then (if x < 16 then (if x < 8 then (if x < 4 then (if x < 2 then (if x < 1 then 1 else 5) else (if x < 3 then 5 else 21)) else (if x < 6 then (if x < 5 then 5 else 21) else (if x < 7 then 21 else 29))) else (if x < 12 then (if x < 10 then (if x < 9 then 3 else 7) else (if x < 11 then 7 else 23)) else (if x < 14 then (if x < 13 then 7 else 23) else (if x < 15 then 23 else 31)))) else (if x < 24 then (if x < 20 then (if x < 18 then (if x < 17 then 131 else 135) else (if x < 19 then 135 else 7)) else (if x < 22 then (if x < 21 then 135 else 7) else (if x < 23 then 7 else 23))) else (if x < 28 then (if x < 26 then (if x < 25 then 135 else 7) else (if x < 27 then 7 else 5)) else (if x < 30 then (if x < 29 then 167 else 39) else (if x < 31 then 39 else 7))))) else (if x < 48 then (if x < 40 then (if x < 36 then (if x < 34 then (if x < 33 then 5 else 21) else (if x < 35 then 21 else 29)) else (if x < 38 then (if x < 37 then 21 else 277) else (if x < 39 then 277 else 285))) else (if x < 44 then (if x < 42 then (if x < 41 then 7 else 23) else (if x < 43 then 23 else 31)) else (if x < 46 then (if x < 45 then 23 else 21) else (if x < 47 then 21 else 29)))) else (if x < 56 then (if x < 52 then (if x < 50 then (if x < 49 then 135 else 7) else (if x < 51 then 7 else 23)) else (if x < 54 then (if x < 53 then 133 else 5) else (if x < 55 then 5 else 21))) else (if x < 60 then (if x < 58 then (if x < 57 then 7 else 23) else (if x < 59 then 23 else 21)) else (if x < 62 then (if x < 61 then 135 else 7) else (if x < 63 then 7 else 5))))))

/-- Auxiliary definition `capG1ValS5` in `K24Metric`. -/
def capG1ValS5 (x : Nat) : Nat :=
  (if x < 32 then (if x < 16 then (if x < 8 then (if x < 4 then (if x < 2 then (if x < 1 then 0 else 4) else (if x < 3 then 4 else 20)) else (if x < 6 then (if x < 5 then 1 else 5) else (if x < 7 then 5 else 21))) else (if x < 12 then (if x < 10 then (if x < 9 then 2 else 6) else (if x < 11 then 6 else 22)) else (if x < 14 then (if x < 13 then 3 else 7) else (if x < 15 then 7 else 23)))) else (if x < 24 then (if x < 20 then (if x < 18 then (if x < 17 then 3 else 7) else (if x < 19 then 7 else 23)) else (if x < 22 then (if x < 21 then 7 else 39) else (if x < 23 then 39 else 7))) else (if x < 28 then (if x < 26 then (if x < 25 then 7 else 39) else (if x < 27 then 39 else 7)) else (if x < 30 then (if x < 29 then 39 else 103) else (if x < 31 then 2087 else 39))))) else (if x < 48 then (if x < 40 then (if x < 36 then (if x < 34 then (if x < 33 then 4 else 20) else (if x < 35 then 20 else 28)) else (if x < 38 then (if x < 37 then 5 else 21) else (if x < 39 then 21 else 29))) else (if x < 44 then (if x < 42 then (if x < 41 then 6 else 22) else (if x < 43 then 22 else 30)) else (if x < 46 then (if x < 45 then 7 else 23) else (if x < 47 then 23 else 31)))) else (if x < 56 then (if x < 52 then (if x < 50 then (if x < 49 then 7 else 5) else (if x < 51 then 23 else 21)) else (if x < 54 then (if x < 53 then 5 else 37) else (if x < 55 then 7 else 5))) else (if x < 60 then (if x < 58 then (if x < 57 then 39 else 7) else (if x < 59 then 7 else 23)) else (if x < 62 then (if x < 61 then 7 else 39) else (if x < 63 then 2055 else 7))))))

/-- Auxiliary definition `capG1Val` in `K24Metric`. -/
def capG1Val (s : Fin 6) (x : Nat) : Nat :=
  match s.val with
  | 0 => capG1ValS0 x
  | 1 => capG1ValS1 x
  | 2 => capG1ValS2 x
  | 3 => capG1ValS3 x
  | 4 => capG1ValS4 x
  | _ => capG1ValS5 x

theorem capG1Val_lt (s : Fin 6) (x : Fin 64) : capG1Val s x.val < 2 ^ 12 := by
  revert s x; decide

/-- Auxiliary definition `capG1` in `K24Metric`. -/
def capG1 (s : Fin 6) (x : Fin 64) : Fin (2 ^ 12) :=
  ⟨capG1Val s x.val, capG1Val_lt s x⟩

/-- Fixed-state weighted edge contraction of `capG1` (`6 × 64 × 6` undirected checks). -/
theorem capG1_fixed_state_contraction (s : Fin 6) :
    ∀ x1 x2 : Fin 64,
      hammingDistNat 12 (capG1 s x1).val (capG1 s x2).val ≤
        weightedHammingDistNat 6 capG1Alpha x1.val x2.val := by
  apply weighted_edge_contraction_implies_all_pairs capG1Alpha (capG1 s)
  apply directed_of_undirected_weighted_edge capG1Alpha (capG1 s)
  have hedge : ∀ (s' : Fin 6) (x : Fin 64) (i : Fin 6),
      bitAt 6 x.val i = false →
      popcountLow 12 ((capG1Val s' x.val) ^^^ (capG1Val s' (x.val + 2 ^ (6 - 1 - i.val)))) ≤ capG1Alpha i := by
    decide
  intro x i hf
  rw [hammingDistNat_eq_popcountLow_xor]
  change popcountLow 12 ((capG1Val s x.val) ^^^ (capG1Val s (flipBit 6 x i).val)) ≤ capG1Alpha i
  rw [flipBit_val_of_false x i hf]
  exact hedge s x i hf

/-- Same-input cross-state contraction of `capG1` (`36 × 64 = 2,304` checks). -/
theorem capG1_cross_state_contraction :
    ∀ (s1 s2 : Fin 6) (x : Fin 64),
      hammingDistNat 12 (capG1 s1 x).val (capG1 s2 x).val ≤ phiK24 s1 s2 := by
  have hpop : ∀ (s1 s2 : Fin 6) (x : Fin 64),
      popcountLow 12 ((capG1Val s1 x.val) ^^^ (capG1Val s2 x.val)) ≤ phiK24 s1 s2 := by
    decide
  intro s1 s2 x
  rw [hammingDistNat_eq_popcountLow_xor]
  exact hpop s1 s2 x

/-- Full all-pairs contraction of `capG1` on all `147,456` `(s1, x1, s2, x2)` pairs via triangle inequality! -/
theorem capG1_contraction :
    ∀ (s1 s2 : Fin 6) (x1 x2 : Fin 64),
      hammingDistNat 12 (capG1 s1 x1).val (capG1 s2 x2).val ≤
        phiK24 s1 s2 + weightedHammingDistNat 6 capG1Alpha x1.val x2.val := by
  intro s1 s2 x1 x2
  have htri := hammingDistNat_triangle 12 (capG1 s1 x1).val (capG1 s1 x2).val (capG1 s2 x2).val
  have h1 := capG1_fixed_state_contraction s1 x1 x2
  have h2 := capG1_cross_state_contraction s1 s2 x2
  omega

/-! ## 6. Vector-Interface Wrappers for `PseudometricSpace` Transducer Soundness -/

/-- Auxiliary definition `initK24Vec` in `K24Metric`. -/
def initK24Vec (x : Fin 4 → Bool) : Fin 6 × (Fin 2 → Bool) :=
  let r := initK24 (encodeBits 4 x)
  (r.1, decodeCut 2 r.2)

/-- Auxiliary definition `stepK24Of2Vec` in `K24Metric`. -/
def stepK24Of2Vec (q : Fin 6) (u : Fin 2 → Bool) : Fin 6 × (Fin 2 → Bool) :=
  let r := stepK24Of2 q (encodeBits 2 u)
  (r.1, decodeCut 2 r.2)

/-- Auxiliary definition `stepK24Of3Vec` in `K24Metric`. -/
def stepK24Of3Vec (q : Fin 6) (u : Fin 3 → Bool) : Fin 6 × (Fin 3 → Bool) :=
  let r := stepK24Of3 q (encodeBits 3 u)
  (r.1, decodeCut 3 r.2)

/-- Auxiliary definition `capG1Vec` in `K24Metric`. -/
def capG1Vec (q : Fin 6) (z : Fin 6 → Bool) : Fin 12 → Bool :=
  decodeCut 12 (capG1 q (encodeBits 6 z))

private theorem decode_encode_id {n : Nat} (z : Fin (2 ^ n)) :
    encodeBits n (decodeCut n z) = z := by
  apply fin_eq_of_bitAt_eq; intro i; rw [bitAt_encodeBits]; rfl

theorem initK24Vec_valid :
    ValidMetricInit phiK24Pseudometric (fun _ => 1) (fun _ => 1) initK24Vec := by
  intro x1 x2
  rw [boolVecDist_eq_hammingDist_unit, boolVecDist_eq_hammingDist_unit]
  unfold initK24Vec; dsimp only [phiK24Pseudometric]
  rw [decode_encode_id, decode_encode_id]
  exact initK24_contraction (encodeBits 4 x1) (encodeBits 4 x2)

theorem stepK24_2Vec_valid :
    ValidMetricStep phiK24Pseudometric phiK24Pseudometric (fun _ => 1) (fun _ => 1) stepK24Of2Vec := by
  intro q1 q2 u1 u2
  rw [boolVecDist_eq_hammingDist_unit, boolVecDist_eq_hammingDist_unit]
  unfold stepK24Of2Vec; dsimp only [phiK24Pseudometric]
  rw [decode_encode_id, decode_encode_id]
  exact stepK24_2_contraction q1 q2 (encodeBits 2 u1) (encodeBits 2 u2)

theorem stepK24_3Vec_valid :
    ValidMetricStep phiK24Pseudometric phiK24Pseudometric (fun _ => 1) (fun _ => 1) stepK24Of3Vec := by
  intro q1 q2 u1 u2
  rw [boolVecDist_eq_hammingDist_unit, boolVecDist_eq_hammingDist_unit]
  unfold stepK24Of3Vec; dsimp only [phiK24Pseudometric]
  rw [decode_encode_id, decode_encode_id]
  exact stepK24_3_contraction q1 q2 (encodeBits 3 u1) (encodeBits 3 u2)

theorem capG1Vec_valid :
    ValidMetricCap phiK24Pseudometric capG1Alpha (fun _ => 1) capG1Vec := by
  intro q1 q2 z1 z2
  rw [boolVecDist_eq_hammingDist_unit, boolVecDist_eq_weightedHamming]
  unfold capG1Vec; dsimp only [phiK24Pseudometric]
  rw [decode_encode_id, decode_encode_id]
  exact capG1_contraction q1 q2 (encodeBits 6 z1) (encodeBits 6 z2)

end HECK24

end

end Papers.hec_ladder_facets
