/-
Copyright (c) 2026 Haris Mekic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haris Mekic
-/
module

public import Papers.zk_goldilocks_poseidon2_fri.GoldilocksField

/-!
# Poseidon2 Canonical `GlElem` State Vectors (`t = 4, 8, 12`), `Digest4`, and Degree-7 S-Box

Formalizes canonical `GlElem`-typed state vectors `State4`, `State8`, `State12`, and
256-bit `Digest4` over `F_{pGl}` (eliminating non-canonical `>= pGl` witness ambiguity),
together with the degree-7 S-box `sbox7Gl` (`x ↦ x^7`), its 4-multiplication addition
chain `sbox7ChainGl`, and unconditional left/right invertibility via `sbox7InvGl` (`x^dInv`).
-/

public section

namespace Papers.zk_goldilocks_poseidon2_fri

/-- Canonical 4-limb (256-bit) Poseidon2 digest over `F_{pGl}`. -/
structure Digest4 where
  /-- Limb 0 of the 256-bit digest. -/
  d0 : GlElem
  /-- Limb 1 of the 256-bit digest. -/
  d1 : GlElem
  /-- Limb 2 of the 256-bit digest. -/
  d2 : GlElem
  /-- Limb 3 of the 256-bit digest. -/
  d3 : GlElem
deriving Repr

@[ext] theorem Digest4.ext {a b : Digest4}
    (h0 : a.d0 = b.d0) (h1 : a.d1 = b.d1) (h2 : a.d2 = b.d2) (h3 : a.d3 = b.d3) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; cases h3; rfl


instance : DecidableEq Digest4 := fun a b =>
  if h0 : a.d0 = b.d0 then if h1 : a.d1 = b.d1 then if h2 : a.d2 = b.d2 then if h3 : a.d3 =
    b.d3 then
    isTrue (Digest4.ext h0 h1 h2 h3) else isFalse (fun h => h3 (congrArg Digest4.d3 h))
    else isFalse (fun h => h2 (congrArg Digest4.d2 h))
    else isFalse (fun h => h1 (congrArg Digest4.d1 h))
    else isFalse (fun h => h0 (congrArg Digest4.d0 h))

/-- Zero 4-limb digest. -/
@[expose] def zeroDigest4 : Digest4 := ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero⟩

instance : Inhabited Digest4 := ⟨zeroDigest4⟩

/-- Canonical width-4 Poseidon2 Goldilocks state vector (`s_i < pGl` enforced by `GlElem`). -/
structure State4 where
  /-- Lane 0 of the width-4 state vector. -/
  s0 : GlElem
  /-- Lane 1 of the width-4 state vector. -/
  s1 : GlElem
  /-- Lane 2 of the width-4 state vector. -/
  s2 : GlElem
  /-- Lane 3 of the width-4 state vector. -/
  s3 : GlElem
deriving Repr

@[ext] theorem State4.ext {a b : State4}
    (h0 : a.s0 = b.s0) (h1 : a.s1 = b.s1) (h2 : a.s2 = b.s2) (h3 : a.s3 = b.s3) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; cases h3; rfl

instance : DecidableEq State4 := fun a b =>
  if h0 : a.s0 = b.s0 then if h1 : a.s1 = b.s1 then if h2 : a.s2 = b.s2 then if h3 : a.s3 =
    b.s3 then
    isTrue (State4.ext h0 h1 h2 h3) else isFalse (fun h => h3 (congrArg State4.s3 h))
    else isFalse (fun h => h2 (congrArg State4.s2 h))
    else isFalse (fun h => h1 (congrArg State4.s1 h))
    else isFalse (fun h => h0 (congrArg State4.s0 h))

/-- Canonical width-8 Poseidon2 Goldilocks state vector (`8 * 64 = 512` bits). -/
structure State8 where
  /-- Lane 0 of the width-8 state vector. -/
  s0 : GlElem
  /-- Lane 1 of the width-8 state vector. -/
  s1 : GlElem
  /-- Lane 2 of the width-8 state vector. -/
  s2 : GlElem
  /-- Lane 3 of the width-8 state vector. -/
  s3 : GlElem
  /-- Lane 4 of the width-8 state vector. -/
  s4 : GlElem
  /-- Lane 5 of the width-8 state vector. -/
  s5 : GlElem
  /-- Lane 6 of the width-8 state vector. -/
  s6 : GlElem
  /-- Lane 7 of the width-8 state vector. -/
  s7 : GlElem
deriving Repr

@[ext] theorem State8.ext {a b : State8}
    (h0 : a.s0 = b.s0) (h1 : a.s1 = b.s1) (h2 : a.s2 = b.s2) (h3 : a.s3 = b.s3)
    (h4 : a.s4 = b.s4) (h5 : a.s5 = b.s5) (h6 : a.s6 = b.s6) (h7 : a.s7 = b.s7) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; cases h3
  cases h4; cases h5; cases h6; cases h7; rfl

instance : DecidableEq State8 := fun a b =>
  if h0 : a.s0 = b.s0 then if h1 : a.s1 = b.s1 then if h2 : a.s2 = b.s2 then if h3 : a.s3 =
    b.s3 then
  if h4 : a.s4 = b.s4 then if h5 : a.s5 = b.s5 then if h6 : a.s6 = b.s6 then if h7 : a.s7 =
    b.s7 then
    isTrue (State8.ext h0 h1 h2 h3 h4 h5 h6 h7) else isFalse (fun h => h7 (congrArg State8.s7 h))
    else isFalse (fun h => h6 (congrArg State8.s6 h))
    else isFalse (fun h => h5 (congrArg State8.s5 h))
    else isFalse (fun h => h4 (congrArg State8.s4 h))
    else isFalse (fun h => h3 (congrArg State8.s3 h))
    else isFalse (fun h => h2 (congrArg State8.s2 h))
    else isFalse (fun h => h1 (congrArg State8.s1 h))
    else isFalse (fun h => h0 (congrArg State8.s0 h))

/-- Canonical width-12 Poseidon2 Goldilocks state vector (`12 * 64 = 768` bits). -/
structure State12 where
  /-- Lane 0 of the width-12 state vector. -/
  s0 : GlElem
  /-- Lane 1 of the width-12 state vector. -/
  s1 : GlElem
  /-- Lane 2 of the width-12 state vector. -/
  s2 : GlElem
  /-- Lane 3 of the width-12 state vector. -/
  s3 : GlElem
  /-- Lane 4 of the width-12 state vector. -/
  s4 : GlElem
  /-- Lane 5 of the width-12 state vector. -/
  s5 : GlElem
  /-- Lane 6 of the width-12 state vector. -/
  s6 : GlElem
  /-- Lane 7 of the width-12 state vector. -/
  s7 : GlElem
  /-- Lane 8 of the width-12 state vector. -/
  s8 : GlElem
  /-- Lane 9 of the width-12 state vector. -/
  s9 : GlElem
  /-- Lane 10 of the width-12 state vector. -/
  s10 : GlElem
  /-- Lane 11 of the width-12 state vector. -/
  s11 : GlElem
deriving Repr

@[ext] theorem State12.ext {a b : State12}
    (h0 : a.s0 = b.s0) (h1 : a.s1 = b.s1) (h2 : a.s2 = b.s2) (h3 : a.s3 = b.s3)
    (h4 : a.s4 = b.s4) (h5 : a.s5 = b.s5) (h6 : a.s6 = b.s6) (h7 : a.s7 = b.s7)
    (h8 : a.s8 = b.s8) (h9 : a.s9 = b.s9) (h10 : a.s10 = b.s10) (h11 : a.s11 = b.s11) :
    a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; cases h3
  cases h4; cases h5; cases h6; cases h7; cases h8; cases h9; cases h10; cases h11; rfl

instance : DecidableEq State12 := fun a b =>
  if h0 : a.s0 = b.s0 then if h1 : a.s1 = b.s1 then if h2 : a.s2 = b.s2 then if h3 : a.s3 =
    b.s3 then
  if h4 : a.s4 = b.s4 then if h5 : a.s5 = b.s5 then if h6 : a.s6 = b.s6 then if h7 : a.s7 =
    b.s7 then
  if h8 : a.s8 = b.s8 then if h9 : a.s9 = b.s9 then if h10 : a.s10 = b.s10 then if h11 : a.s11 =
    b.s11 then
    isTrue (State12.ext h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
    else isFalse (fun h => h11 (congrArg State12.s11 h))
    else isFalse (fun h => h10 (congrArg State12.s10 h))
    else isFalse (fun h => h9 (congrArg State12.s9 h))
    else isFalse (fun h => h8 (congrArg State12.s8 h))
    else isFalse (fun h => h7 (congrArg State12.s7 h))
    else isFalse (fun h => h6 (congrArg State12.s6 h))
    else isFalse (fun h => h5 (congrArg State12.s5 h))
    else isFalse (fun h => h4 (congrArg State12.s4 h))
    else isFalse (fun h => h3 (congrArg State12.s3 h))
    else isFalse (fun h => h2 (congrArg State12.s2 h))
    else isFalse (fun h => h1 (congrArg State12.s1 h))
    else isFalse (fun h => h0 (congrArg State12.s0 h))

/-- Zero width-4 state vector. -/
@[expose] def zero4 : State4 := ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero⟩

/-- Zero width-8 state vector. -/
@[expose] def zero8 : State8 :=
  ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero,
   GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero⟩

/-- Zero width-12 state vector. -/
@[expose] def zero12 : State12 :=
  ⟨GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero,
   GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero,
   GlElem.zero, GlElem.zero, GlElem.zero, GlElem.zero⟩

instance : Inhabited State4 := ⟨zero4⟩
instance : Inhabited State8 := ⟨zero8⟩
instance : Inhabited State12 := ⟨zero12⟩

/-- Lane-wise addition over `F_{pGl}^4`. -/
@[expose] def stateAdd (a b : State4) : State4 :=
  ⟨GlElem.add a.s0 b.s0, GlElem.add a.s1 b.s1, GlElem.add a.s2 b.s2, GlElem.add a.s3 b.s3⟩

/-- Lane-wise subtraction over `F_{pGl}^4`. -/
@[expose] def stateSub (a b : State4) : State4 :=
  ⟨GlElem.sub a.s0 b.s0, GlElem.sub a.s1 b.s1, GlElem.sub a.s2 b.s2, GlElem.sub a.s3 b.s3⟩

/-- Scalar multiplication over `F_{pGl}^4`. -/
@[expose] def stateScale (c : GlElem) (s : State4) : State4 :=
  ⟨GlElem.mul c s.s0, GlElem.mul c s.s1, GlElem.mul c s.s2, GlElem.mul c s.s3⟩

/-- Cyclic left rotation of a width-4 state `(s0, s1, s2, s3) ↦ (s1, s2, s3, s0)`. -/
@[expose] def stateRotL (s : State4) : State4 :=
  ⟨s.s1, s.s2, s.s3, s.s0⟩

/-- Hamming weight of a canonical width-4 state vector (number of nonzero lanes). -/
@[expose] def hammingWeight4 (s : State4) : Nat :=
  (if s.s0 = GlElem.zero then 0 else 1) +
  (if s.s1 = GlElem.zero then 0 else 1) +
  (if s.s2 = GlElem.zero then 0 else 1) +
  (if s.s3 = GlElem.zero then 0 else 1)

/-- Lane-wise addition over `F_{pGl}^8`. -/
@[expose] def state8Add (a b : State8) : State8 :=
  ⟨GlElem.add a.s0 b.s0, GlElem.add a.s1 b.s1, GlElem.add a.s2 b.s2, GlElem.add a.s3 b.s3,
   GlElem.add a.s4 b.s4, GlElem.add a.s5 b.s5, GlElem.add a.s6 b.s6, GlElem.add a.s7 b.s7⟩

/-- Lane-wise subtraction over `F_{pGl}^8`. -/
@[expose] def state8Sub (a b : State8) : State8 :=
  ⟨GlElem.sub a.s0 b.s0, GlElem.sub a.s1 b.s1, GlElem.sub a.s2 b.s2, GlElem.sub a.s3 b.s3,
   GlElem.sub a.s4 b.s4, GlElem.sub a.s5 b.s5, GlElem.sub a.s6 b.s6, GlElem.sub a.s7 b.s7⟩

/-- Lane-wise addition over `F_{pGl}^12`. -/
@[expose] def state12Add (a b : State12) : State12 :=
  ⟨GlElem.add a.s0 b.s0, GlElem.add a.s1 b.s1, GlElem.add a.s2 b.s2, GlElem.add a.s3 b.s3,
   GlElem.add a.s4 b.s4, GlElem.add a.s5 b.s5, GlElem.add a.s6 b.s6, GlElem.add a.s7 b.s7,
   GlElem.add a.s8 b.s8, GlElem.add a.s9 b.s9, GlElem.add a.s10 b.s10, GlElem.add a.s11 b.s11⟩

/-- Lane-wise subtraction over `F_{pGl}^12`. -/
@[expose] def state12Sub (a b : State12) : State12 :=
  ⟨GlElem.sub a.s0 b.s0, GlElem.sub a.s1 b.s1, GlElem.sub a.s2 b.s2, GlElem.sub a.s3 b.s3,
   GlElem.sub a.s4 b.s4, GlElem.sub a.s5 b.s5, GlElem.sub a.s6 b.s6, GlElem.sub a.s7 b.s7,
   GlElem.sub a.s8 b.s8, GlElem.sub a.s9 b.s9, GlElem.sub a.s10 b.s10, GlElem.sub a.s11 b.s11⟩

-- ============================================================================
-- Section 1: Exact Poseidon2 `x^7` S-Box & Unconditional Bijection
-- ============================================================================

/-- Poseidon2 Goldilocks S-box `x ↦ x^7 mod pGl` on `Nat`. -/
@[expose] def sbox7 (x : Nat) : Nat := glPow x 7

/-- Optimal 4-multiplication addition chain for `x^7 mod pGl`: `x^2, x^3, x^6, x^7`. -/
@[expose] def sbox7Chain (x : Nat) : Nat :=
  let x2 := glMul x x
  let x3 := glMul x2 x
  let x6 := glMul x3 x3
  glMul x6 x

/-- Exact algebraic inverse S-box `x ↦ x^dInv mod pGl` on `Nat`. -/
@[expose] def sbox7Inv (x : Nat) : Nat := glPow x dInv

/-- Canonical `GlElem` S-box `x ↦ x^7`. -/
@[expose] def sbox7Gl (x : GlElem) : GlElem := ⟨sbox7 x.val, glPow_lt _ _⟩

/-- Canonical `GlElem` 4-multiplication addition chain for `x^7`. -/
@[expose] def sbox7ChainGl (x : GlElem) : GlElem :=
  let x2 := GlElem.mul x x
  let x3 := GlElem.mul x2 x
  let x6 := GlElem.mul x3 x3
  GlElem.mul x6 x

/-- Canonical `GlElem` inverse S-box `x ↦ x^dInv`. -/
@[expose] def sbox7InvGl (x : GlElem) : GlElem := ⟨sbox7Inv x.val, glPow_lt _ _⟩

/-- Full-state external S-box layer (`t = 4`). -/
@[expose] def sbox7State (s : State4) : State4 :=
  ⟨sbox7Gl s.s0, sbox7Gl s.s1, sbox7Gl s.s2, sbox7Gl s.s3⟩

/-- Full-state inverse S-box layer (`t = 4`). -/
@[expose] def sbox7InvState (s : State4) : State4 :=
  ⟨sbox7InvGl s.s0, sbox7InvGl s.s1, sbox7InvGl s.s2, sbox7InvGl s.s3⟩

/-- Full-state external S-box layer (`t = 8`). -/
@[expose] def sbox7State8 (s : State8) : State8 :=
  ⟨sbox7Gl s.s0, sbox7Gl s.s1, sbox7Gl s.s2, sbox7Gl s.s3,
   sbox7Gl s.s4, sbox7Gl s.s5, sbox7Gl s.s6, sbox7Gl s.s7⟩

/-- Full-state inverse S-box layer (`t = 8`). -/
@[expose] def sbox7InvState8 (s : State8) : State8 :=
  ⟨sbox7InvGl s.s0, sbox7InvGl s.s1, sbox7InvGl s.s2, sbox7InvGl s.s3,
   sbox7InvGl s.s4, sbox7InvGl s.s5, sbox7InvGl s.s6, sbox7InvGl s.s7⟩

/-- Full-state external S-box layer (`t = 12`). -/
@[expose] def sbox7State12 (s : State12) : State12 :=
  ⟨sbox7Gl s.s0, sbox7Gl s.s1, sbox7Gl s.s2, sbox7Gl s.s3,
   sbox7Gl s.s4, sbox7Gl s.s5, sbox7Gl s.s6, sbox7Gl s.s7,
   sbox7Gl s.s8, sbox7Gl s.s9, sbox7Gl s.s10, sbox7Gl s.s11⟩

/-- Full-state inverse S-box layer (`t = 12`). -/
@[expose] def sbox7InvState12 (s : State12) : State12 :=
  ⟨sbox7InvGl s.s0, sbox7InvGl s.s1, sbox7InvGl s.s2, sbox7InvGl s.s3,
   sbox7InvGl s.s4, sbox7InvGl s.s5, sbox7InvGl s.s6, sbox7InvGl s.s7,
   sbox7InvGl s.s8, sbox7InvGl s.s9, sbox7InvGl s.s10, sbox7InvGl s.s11⟩

theorem sbox7_eq_pow7_mod (x : Nat) : sbox7 x = x ^ 7 % pGl :=
  glPow_eq_natPow_mod x 7

theorem sbox7Chain_eq_sbox7 (x : Nat) : sbox7Chain x = sbox7 x := by
  unfold sbox7Chain glMul
  rw [sbox7_eq_pow7_mod]
  dsimp only
  have hp7 : x * x * x * (x * x * x) * x = x ^ 7 := by
    simp [Nat.pow_succ, Nat.mul_assoc]
  rw [← hp7]
  simp only [Nat.mul_mod, Nat.mod_mod]

theorem sbox7ChainGl_eq_sbox7Gl (x : GlElem) : sbox7ChainGl x = sbox7Gl x :=
  GlElem.ext (sbox7Chain_eq_sbox7 x.val)

theorem sbox7_lt_pGl (x : Nat) : sbox7 x < pGl := glPow_lt x 7

theorem sbox7_mod_invariant (x : Nat) : sbox7 (x % pGl) = sbox7 x := by
  rw [← sbox7Chain_eq_sbox7, ← sbox7Chain_eq_sbox7]
  unfold sbox7Chain glMul
  dsimp only
  simp only [Nat.mul_mod, Nat.mod_mod]

theorem sbox7_zero : sbox7 0 = 0 := by
  rw [sbox7_eq_pow7_mod]; decide

theorem sbox7_one : sbox7 1 = 1 := by
  rw [sbox7_eq_pow7_mod]; decide

theorem sbox7Gl_zero : sbox7Gl GlElem.zero = GlElem.zero :=
  GlElem.ext sbox7_zero

theorem sbox7Gl_one : sbox7Gl GlElem.one = GlElem.one :=
  GlElem.ext sbox7_one

theorem sbox7_mul (x y : Nat) : sbox7 (glMul x y) = glMul (sbox7 x) (sbox7 y) :=
  glMul_pow x y 7

theorem sbox7Gl_mul (x y : GlElem) :
    sbox7Gl (GlElem.mul x y) = GlElem.mul (sbox7Gl x) (sbox7Gl y) :=
  GlElem.ext (sbox7_mul x.val y.val)

theorem sbox7_neg (x : Nat) : sbox7 (glNeg x) = glNeg (sbox7 x) := by
  have hsq : glMul (glNeg x) (glNeg x) = glMul x x := by
    rw [glMul_neg_left, glMul_neg_right, glNeg_glNeg]
    exact Nat.mod_eq_of_lt (glMul_lt x x)
  have hcube : glMul (glMul x x) (glNeg x) = glNeg (glMul (glMul x x) x) :=
    glMul_neg_right (glMul x x) x
  have h6 : glMul (glNeg (glMul (glMul x x) x)) (glNeg (glMul (glMul x x) x)) =
      glMul (glMul (glMul x x) x) (glMul (glMul x x) x) := by
    rw [glMul_neg_left, glMul_neg_right, glNeg_glNeg]
    exact Nat.mod_eq_of_lt (glMul_lt _ _)
  rw [← sbox7Chain_eq_sbox7, ← sbox7Chain_eq_sbox7]
  unfold sbox7Chain
  dsimp only
  rw [hsq, hcube, h6, glMul_neg_right]

theorem sbox7Gl_neg (x : GlElem) : sbox7Gl (GlElem.neg x) = GlElem.neg (sbox7Gl x) :=
  GlElem.ext (sbox7_neg x.val)

theorem sbox7_bezout_dvd : (pGl - 1) ∣ (7 * dInv - 1) := by
  refine ⟨4, ?_⟩
  have h := bezout_seven_pGl_sub_one
  omega

private theorem glPow_zero_pos (e : Nat) (he : 0 < e) : glPow 0 e = 0 := by
  rw [glPow_eq_natPow_mod]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0) with ⟨k, rfl⟩
  rw [Nat.zero_pow (Nat.succ_pos k)]
  rfl

private theorem glPow_mod_base (x e : Nat) : glPow (x % pGl) e = glPow x e := by
  rw [glPow_eq_natPow_mod, glPow_eq_natPow_mod]
  induction e with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

theorem sbox7Inv_sbox7 (x : Nat) : sbox7Inv (sbox7 x) = glNorm x := by
  unfold sbox7Inv sbox7
  rw [← glPow_mul, bezout_seven_pGl_sub_one, glPow_add]
  by_cases h0 : x % pGl = 0
  · rw [← glPow_mod_base x 1, ← glPow_mod_base x (4 * (pGl - 1)), h0]
    rw [glPow_zero_pos 1 (by decide), glMul_zero_left]
    exact h0.symm
  · have hf : glPow x (pGl - 1) = 1 := gl_fermat_little x h0
    have h4 : glPow x (4 * (pGl - 1)) = 1 := by
      rw [Nat.mul_comm, glPow_mul, hf, glPow_eq_natPow_mod, Nat.one_pow]
      rfl
    rw [h4, glMul_one_right]
    rw [glPow_eq_natPow_mod, Nat.pow_one]
    unfold glNorm
    rw [Nat.mod_mod]

theorem sbox7_sbox7Inv (x : Nat) : sbox7 (sbox7Inv x) = glNorm x := by
  unfold sbox7 sbox7Inv
  rw [← glPow_mul, Nat.mul_comm, glPow_mul]
  exact sbox7Inv_sbox7 x

theorem sbox7InvGl_sbox7Gl (x : GlElem) : sbox7InvGl (sbox7Gl x) = x := by
  apply GlElem.ext
  change sbox7Inv (sbox7 x.val) = x.val
  rw [sbox7Inv_sbox7, glNorm, Nat.mod_eq_of_lt x.isLt]

theorem sbox7Gl_sbox7InvGl (x : GlElem) : sbox7Gl (sbox7InvGl x) = x := by
  apply GlElem.ext
  change sbox7 (sbox7Inv x.val) = x.val
  rw [sbox7_sbox7Inv, glNorm, Nat.mod_eq_of_lt x.isLt]

theorem sbox7_injective (x y : Nat) (hx : x < pGl) (hy : y < pGl)
    (heq : sbox7 x = sbox7 y) : x = y := by
  have h1 : sbox7Inv (sbox7 x) = sbox7Inv (sbox7 y) := by rw [heq]
  rw [sbox7Inv_sbox7, sbox7Inv_sbox7] at h1
  unfold glNorm at h1
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
  exact h1

theorem sbox7Gl_injective {x y : GlElem} (heq : sbox7Gl x = sbox7Gl y) : x = y := by
  have h1 := congrArg sbox7InvGl heq
  rwa [sbox7InvGl_sbox7Gl, sbox7InvGl_sbox7Gl] at h1

theorem sbox7_surjective (y : Nat) (hy : y < pGl) :
    ∃ x : Nat, x < pGl ∧ sbox7 x = y := by
  refine ⟨sbox7Inv y, glPow_lt y dInv, ?_⟩
  rw [sbox7_sbox7Inv]
  exact Nat.mod_eq_of_lt hy

theorem sbox7Gl_surjective (y : GlElem) : ∃ x : GlElem, sbox7Gl x = y :=
  ⟨sbox7InvGl y, sbox7Gl_sbox7InvGl y⟩

/-- Cyclic left rotation preserves Hamming weight. -/
theorem hammingWeight4_rotL (s : State4) : hammingWeight4 (stateRotL s) = hammingWeight4 s := by
  cases s; unfold hammingWeight4 stateRotL; dsimp only; omega

/-- Subtracting an added round-constant vector recovers the canonical `State4`. -/
theorem stateSub_stateAdd_cancel (s rc : State4) :
    stateSub (stateAdd s rc) rc = s := by
  cases s; cases rc
  unfold stateSub stateAdd
  simp only [GlElem.add_sub_cancel]

/-- Adding a subtracted round-constant vector recovers the canonical `State4`. -/
theorem stateAdd_stateSub_cancel (s rc : State4) :
    stateAdd (stateSub s rc) rc = s := by
  cases s; cases rc
  unfold stateAdd stateSub
  simp only [GlElem.sub_eq_add_neg, GlElem.add_assoc, GlElem.add_neg_left, GlElem.add_zero_right]

/-- Subtracting an added round-constant vector recovers `State8`. -/
theorem state8Sub_state8Add_cancel (s rc : State8) :
    state8Sub (state8Add s rc) rc = s := by
  cases s; cases rc
  unfold state8Sub state8Add
  simp only [GlElem.add_sub_cancel]

/-- Adding a subtracted round-constant vector recovers `State8`. -/
theorem state8Add_state8Sub_cancel (s rc : State8) :
    state8Add (state8Sub s rc) rc = s := by
  cases s; cases rc
  unfold state8Add state8Sub
  simp only [GlElem.sub_eq_add_neg, GlElem.add_assoc, GlElem.add_neg_left, GlElem.add_zero_right]

/-- Subtracting an added round-constant vector recovers `State12`. -/
theorem state12Sub_state12Add_cancel (s rc : State12) :
    state12Sub (state12Add s rc) rc = s := by
  cases s; cases rc
  unfold state12Sub state12Add
  simp only [GlElem.add_sub_cancel]

/-- Adding a subtracted round-constant vector recovers `State12`. -/
theorem state12Add_state12Sub_cancel (s rc : State12) :
    state12Add (state12Sub s rc) rc = s := by
  cases s; cases rc
  unfold state12Add state12Sub
  simp only [GlElem.sub_eq_add_neg, GlElem.add_assoc, GlElem.add_neg_left, GlElem.add_zero_right]

/-- Left inverse of full-state external S-box (`t = 4`). -/
theorem sbox7InvState_sbox7State (s : State4) : sbox7InvState (sbox7State s) = s := by
  cases s; unfold sbox7InvState sbox7State; simp only [sbox7InvGl_sbox7Gl]

/-- Right inverse of full-state external S-box (`t = 4`). -/
theorem sbox7State_sbox7InvState (s : State4) : sbox7State (sbox7InvState s) = s := by
  cases s; unfold sbox7State sbox7InvState; simp only [sbox7Gl_sbox7InvGl]

/-- Left inverse of full-state external S-box (`t = 8`). -/
theorem sbox7InvState8_sbox7State8 (s : State8) : sbox7InvState8 (sbox7State8 s) = s := by
  cases s; unfold sbox7InvState8 sbox7State8; simp only [sbox7InvGl_sbox7Gl]

/-- Right inverse of full-state external S-box (`t = 8`). -/
theorem sbox7State8_sbox7InvState8 (s : State8) : sbox7State8 (sbox7InvState8 s) = s := by
  cases s; unfold sbox7State8 sbox7InvState8; simp only [sbox7Gl_sbox7InvGl]

/-- Left inverse of full-state external S-box (`t = 12`). -/
theorem sbox7InvState12_sbox7State12 (s : State12) : sbox7InvState12 (sbox7State12 s) = s := by
  cases s; unfold sbox7InvState12 sbox7State12; simp only [sbox7InvGl_sbox7Gl]

/-- Right inverse of full-state external S-box (`t = 12`). -/
theorem sbox7State12_sbox7InvState12 (s : State12) : sbox7State12 (sbox7InvState12 s) = s := by
  cases s; unfold sbox7State12 sbox7InvState12; simp only [sbox7Gl_sbox7InvGl]

end Papers.zk_goldilocks_poseidon2_fri
