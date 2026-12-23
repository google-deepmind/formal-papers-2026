module

/-
Copyright (c) 2026 Haris Mekic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haris Mekic
-/

/-!
# Keccak-f[1600] Permutation, Nonlinear `χ` Bijection, and Domain-Padding Separation

Standalone Zero-Mathlib Lean `4.36.0` formalization of the Ethereum Keccak-256 and NIST FIPS-202
SHA3-256 sponge core (`Keccak-f[1600]`, 5x5 `UInt64` lanes, 24 rounds `θ`, `ρ`, `π`, `χ`, `ι`):
- Exact 64-bit cyclic rotation algebra (`rotl64`, `rotr64`): exact left/right inverses,
  additivity, `GF(2)` XOR linearity, and injectivity.
- Exact `ρ` (rho) lane-rotation step bijection (`rhoStep`, `rhoInv`) with FIPS-202 offsets `< 64`.
- Exact `π` (pi) 5x5 lane-index permutation bijection (`piSrc`, `piDst`, `piStep`, `piInv`),
  XOR linearity, and origin fixed-point `(0, 0)`.
- Exact `χ` (chi) 5-bit nonlinear bijection on EVERY 5-lane row `(UInt64)^5` (`Row5`) and full
  1600-bit `State5x5`: proves `chiRow^4 = id` (`chiRow_order_4`), hence explicit bitwise inverse
  `chiRowInv = chiRow^3`, full bijectivity (`chiRow_injective`, `chiRow_surjective`,
  `chiStep_injective`), and zero-state preservation.
- Exact `θ` (theta) linear diffusion: `GF(2)` XOR linearity, zero-state preservation, exact
  column-parity law `colParity (thetaStep s) x = colParity s x ^^^ thetaD s x`, exact
  total-parity 1-bit rotation `totalParity (thetaStep s) = rotl64 (totalParity s) 1`, and
  column-parity kernel (`CP-kernel`) fixed-point invariance.
- Exact `ι` (iota) involution (`iotaStep (iotaStep s rc) rc = s`), lane-isolation off `(0, 0)`,
  and 24-round RC schedule invariants (all 24 constants nonzero and every round breaks all-zero
  state symmetry).
- Exact **Ethereum Keccak-256 (`0x01`) vs. NIST SHA3-256 (`0x06`) Domain-Padding Separation
  Theorem** (`ethPad_ne_sha3Pad` on EVERY message of ANY length, including the critical
  `len % 136 = 135` boundary `0x81 ≠ 0x86`) plus unconditional `pad10*1` injectivity
  (`pad101_injective`).
- Executable 24-round `keccakF1600`, Ethereum `keccak256`, NIST `sha3256`, and 4-byte ABI
  function selector `ethSelector4` (32-byte / 4-byte output lengths and determinism).
-/

public section

namespace Papers.keccak_f1600_domain_separation

/-! ## 1. 64-Bit Cyclic Rotation Algebra (`rotl64`, `rotr64`) -/

/-- Left cyclic rotation of a 64-bit lane by `r` bits (`mod 64`). -/
def rotl64 (x : UInt64) (r : Nat) : UInt64 :=
  let k := r % 64
  if k = 0 then x
  else (x <<< UInt64.ofNat k) ||| (x >>> UInt64.ofNat (64 - k))

/-- Right cyclic rotation of a 64-bit lane by `r` bits (`mod 64`). -/
def rotr64 (x : UInt64) (r : Nat) : UInt64 :=
  let k := r % 64
  if k = 0 then x
  else (x >>> UInt64.ofNat k) ||| (x <<< UInt64.ofNat (64 - k))

private theorem uint64_shiftLeft_getLsbD (x : UInt64) (k i : Nat) (hk : k < 64) (hi : i < 64) :
    (x <<< UInt64.ofNat k).toBitVec.getLsbD i =
      if i < k then false else x.toBitVec.getLsbD (i - k) := by
  have hk_mod : (UInt64.ofNat k).toNat % 64 = k := by
    have : (UInt64.ofNat k).toNat = k := by
      change (BitVec.ofNat 64 k).toNat = k
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq']
  have hsh : ((UInt64.ofNat k).toBitVec % 64).toNat = k := by
    rw [BitVec.toNat_umod]
    change (UInt64.ofNat k).toNat % 64 = k
    exact hk_mod
  rw [hsh, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < k
  · simp [hlt]
  · simp [hlt, hi]

private theorem uint64_shiftRight_getLsbD (x : UInt64) (k i : Nat) (hk : k < 64) :
    (x >>> UInt64.ofNat k).toBitVec.getLsbD i = x.toBitVec.getLsbD (k + i) := by
  have hk_mod : (UInt64.ofNat k).toNat % 64 = k := by
    have : (UInt64.ofNat k).toNat = k := by
      change (BitVec.ofNat 64 k).toNat = k
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq']
  have hsh : ((UInt64.ofNat k).toBitVec % 64).toNat = k := by
    rw [BitVec.toNat_umod]
    change (UInt64.ofNat k).toNat % 64 = k
    exact hk_mod
  rw [hsh, BitVec.getLsbD_ushiftRight, Nat.add_comm]

private theorem rotl64_getLsbD (x : UInt64) (r i : Nat) (hi : i < 64) :
    (rotl64 x r).toBitVec.getLsbD i = x.toBitVec.getLsbD ((i + 64 - r % 64) % 64) := by
  unfold rotl64
  dsimp only
  split
  · rename_i h0
    rw [h0]
    have hidx : (i + 64 - 0) % 64 = i := by omega
    rw [hidx]
  · rename_i hne
    have hk_lt : r % 64 < 64 := Nat.mod_lt r (by decide)
    have h64k_lt : 64 - r % 64 < 64 := by omega
    rw [UInt64.toBitVec_or, BitVec.getLsbD_or,
        uint64_shiftLeft_getLsbD x (r % 64) i hk_lt hi,
        uint64_shiftRight_getLsbD x (64 - r % 64) i h64k_lt]
    by_cases hlt : i < r % 64
    · simp only [hlt, ↓reduceIte, Bool.false_or]
      have hidx : 64 - r % 64 + i = (i + 64 - r % 64) % 64 := by omega
      rw [hidx]
    · simp only [hlt, ↓reduceIte]
      have hge : 64 ≤ 64 - r % 64 + i := by omega
      have hfalse : x.toBitVec.getLsbD (64 - r % 64 + i) = false :=
        BitVec.getLsbD_of_ge x.toBitVec (64 - r % 64 + i) hge
      rw [hfalse, Bool.or_false]
      have hidx : i - r % 64 = (i + 64 - r % 64) % 64 := by omega
      rw [hidx]

private theorem rotr64_getLsbD (x : UInt64) (r i : Nat) (hi : i < 64) :
    (rotr64 x r).toBitVec.getLsbD i = x.toBitVec.getLsbD ((i + r % 64) % 64) := by
  unfold rotr64
  dsimp only
  split
  · rename_i h0
    rw [h0]
    have hidx : (i + 0) % 64 = i := by omega
    rw [hidx]
  · rename_i hne
    have hk_lt : r % 64 < 64 := Nat.mod_lt r (by decide)
    have h64k_lt : 64 - r % 64 < 64 := by omega
    rw [UInt64.toBitVec_or, BitVec.getLsbD_or,
        uint64_shiftRight_getLsbD x (r % 64) i hk_lt,
        uint64_shiftLeft_getLsbD x (64 - r % 64) i h64k_lt hi]
    by_cases hlt : i < 64 - r % 64
    · simp only [hlt, ↓reduceIte, Bool.or_false]
      have hidx : r % 64 + i = (i + r % 64) % 64 := by omega
      rw [hidx]
    · simp only [hlt, ↓reduceIte]
      have hge : 64 ≤ r % 64 + i := by omega
      have hfalse : x.toBitVec.getLsbD (r % 64 + i) = false :=
        BitVec.getLsbD_of_ge x.toBitVec (r % 64 + i) hge
      rw [hfalse, Bool.false_or]
      have hidx : i - (64 - r % 64) = (i + r % 64) % 64 := by omega
      rw [hidx]

theorem rotl64_zero (x : UInt64) : rotl64 x 0 = x := by
  unfold rotl64; rfl

theorem rotr64_zero (x : UInt64) : rotr64 x 0 = x := by
  unfold rotr64; rfl

theorem rotl64_mod64 (x : UInt64) (r : Nat) : rotl64 x (r % 64) = rotl64 x r := by
  unfold rotl64
  simp

theorem rotl64_rotr64 (x : UInt64) (r : Nat) : rotl64 (rotr64 x r) r = x := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rotl64_getLsbD _ r i hi, rotr64_getLsbD _ r _ (Nat.mod_lt _ (by decide))]
  have hidx : ((i + 64 - r % 64) % 64 + r % 64) % 64 = i := by omega
  rw [hidx]

theorem rotr64_rotl64 (x : UInt64) (r : Nat) : rotr64 (rotl64 x r) r = x := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rotr64_getLsbD _ r i hi, rotl64_getLsbD _ r _ (Nat.mod_lt _ (by decide))]
  have hidx : ((i + r % 64) % 64 + 64 - r % 64) % 64 = i := by omega
  rw [hidx]

theorem rotl64_add (x : UInt64) (r1 r2 : Nat) :
    rotl64 (rotl64 x r1) r2 = rotl64 x (r1 + r2) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rotl64_getLsbD _ r2 i hi,
      rotl64_getLsbD _ r1 _ (Nat.mod_lt _ (by decide)),
      rotl64_getLsbD _ (r1 + r2) i hi]
  have hidx :
      ((i + 64 - r2 % 64) % 64 + 64 - r1 % 64) % 64 = (i + 64 - (r1 + r2) % 64) % 64 := by
    omega
  rw [hidx]

theorem rotl64_xor (x y : UInt64) (r : Nat) :
    rotl64 (x ^^^ y) r = rotl64 x r ^^^ rotl64 y r := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rotl64_getLsbD _ r i hi, UInt64.toBitVec_xor, BitVec.getLsbD_xor,
      UInt64.toBitVec_xor, BitVec.getLsbD_xor,
      rotl64_getLsbD x r i hi, rotl64_getLsbD y r i hi]

theorem rotl64_zero_word (r : Nat) : rotl64 0 r = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rotl64_getLsbD 0 r i hi]
  simp

theorem rotl64_injective (r : Nat) {x y : UInt64} (h : rotl64 x r = rotl64 y r) : x = y := by
  have h1 := congrArg (fun w => rotr64 w r) h
  rwa [rotr64_rotl64, rotr64_rotl64] at h1

/-! ## 2. Materialized 5x5 `Keccak-f[1600]` State (`Row5`, `State5x5`) -/

/-- A 5-lane row of `UInt64` words (320 bits), the exact domain of the nonlinear `χ` bijection. -/
structure Row5 where
  /-- Column 0 (`x = 0`) 64-bit lane. -/
  c0 : UInt64
  /-- Column 1 (`x = 1`) 64-bit lane. -/
  c1 : UInt64
  /-- Column 2 (`x = 2`) 64-bit lane. -/
  c2 : UInt64
  /-- Column 3 (`x = 3`) 64-bit lane. -/
  c3 : UInt64
  /-- Column 4 (`x = 4`) 64-bit lane. -/
  c4 : UInt64
  deriving Repr, DecidableEq, Inhabited

/-- Materialized 5x5 `Keccak-f[1600]` state (`25 * 64 = 1600` bits). -/
structure State5x5 where
  /-- Row 0 (`y = 0`) 5-lane slice. -/
  r0 : Row5
  /-- Row 1 (`y = 1`) 5-lane slice. -/
  r1 : Row5
  /-- Row 2 (`y = 2`) 5-lane slice. -/
  r2 : Row5
  /-- Row 3 (`y = 3`) 5-lane slice. -/
  r3 : Row5
  /-- Row 4 (`y = 4`) 5-lane slice. -/
  r4 : Row5
  deriving Repr, DecidableEq, Inhabited

/-- Read lane `x : Fin 5` from a 5-lane row. -/
def Row5.get (r : Row5) (x : Fin 5) : UInt64 :=
  match x.val with
  | 0 => r.c0
  | 1 => r.c1
  | 2 => r.c2
  | 3 => r.c3
  | _ => r.c4

/-- Construct a 5-lane row from a function `Fin 5 → UInt64`. -/
def Row5.ofFn (f : Fin 5 → UInt64) : Row5 :=
  { c0 := f ⟨0, by decide⟩
    c1 := f ⟨1, by decide⟩
    c2 := f ⟨2, by decide⟩
    c3 := f ⟨3, by decide⟩
    c4 := f ⟨4, by decide⟩ }

/-- All-zero 5-lane row. -/
def Row5.zero : Row5 := ⟨0, 0, 0, 0, 0⟩

/-- Lane-wise XOR of two 5-lane rows. -/
def Row5.xor (a b : Row5) : Row5 :=
  ⟨a.c0 ^^^ b.c0, a.c1 ^^^ b.c1, a.c2 ^^^ b.c2, a.c3 ^^^ b.c3, a.c4 ^^^ b.c4⟩

/-- Read row `y : Fin 5` from a 5x5 state. -/
def State5x5.getRow (s : State5x5) (y : Fin 5) : Row5 :=
  match y.val with
  | 0 => s.r0
  | 1 => s.r1
  | 2 => s.r2
  | 3 => s.r3
  | _ => s.r4

/-- Read lane `(x, y)` from a 5x5 state. -/
def State5x5.get (s : State5x5) (x y : Fin 5) : UInt64 :=
  (s.getRow y).get x

/-- Construct a 5x5 state from a row-indexed function `Fin 5 → Row5`. -/
def State5x5.ofRows (f : Fin 5 → Row5) : State5x5 :=
  { r0 := f ⟨0, by decide⟩
    r1 := f ⟨1, by decide⟩
    r2 := f ⟨2, by decide⟩
    r3 := f ⟨3, by decide⟩
    r4 := f ⟨4, by decide⟩ }

/-- Construct a 5x5 state from a lane-indexed function `Fin 5 → Fin 5 → UInt64`. -/
def State5x5.ofFn (f : Fin 5 → Fin 5 → UInt64) : State5x5 :=
  State5x5.ofRows fun y => Row5.ofFn fun x => f x y

/-- All-zero 1600-bit Keccak state. -/
def zeroState : State5x5 :=
  ⟨Row5.zero, Row5.zero, Row5.zero, Row5.zero, Row5.zero⟩

/-- Lane-wise XOR of two 1600-bit Keccak states. -/
def stateXor (a b : State5x5) : State5x5 :=
  ⟨Row5.xor a.r0 b.r0, Row5.xor a.r1 b.r1, Row5.xor a.r2 b.r2,
   Row5.xor a.r3 b.r3, Row5.xor a.r4 b.r4⟩

private theorem Row5.ext {a b : Row5} (h : ∀ x : Fin 5, a.get x = b.get x) : a = b := by
  cases a; cases b
  have h0 := h ⟨0, by decide⟩
  have h1 := h ⟨1, by decide⟩
  have h2 := h ⟨2, by decide⟩
  have h3 := h ⟨3, by decide⟩
  have h4 := h ⟨4, by decide⟩
  simp only [Row5.get] at h0 h1 h2 h3 h4
  subst h0; subst h1; subst h2; subst h3; subst h4; rfl

private theorem Row5.get_ofFn (f : Fin 5 → UInt64) (x : Fin 5) :
    (Row5.ofFn f).get x = f x := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

private theorem State5x5.extRows {a b : State5x5} (h : ∀ y : Fin 5, a.getRow y = b.getRow y) :
    a = b := by
  cases a; cases b
  have h0 := h ⟨0, by decide⟩
  have h1 := h ⟨1, by decide⟩
  have h2 := h ⟨2, by decide⟩
  have h3 := h ⟨3, by decide⟩
  have h4 := h ⟨4, by decide⟩
  simp only [State5x5.getRow] at h0 h1 h2 h3 h4
  subst h0; subst h1; subst h2; subst h3; subst h4; rfl

theorem State5x5.ext {a b : State5x5} (h : ∀ x y : Fin 5, a.get x y = b.get x y) : a = b := by
  apply State5x5.extRows
  intro y
  apply Row5.ext
  intro x
  exact h x y

private theorem State5x5.getRow_ofRows (f : Fin 5 → Row5) (y : Fin 5) :
    (State5x5.ofRows f).getRow y = f y := by
  rcases y with ⟨v, hv⟩
  match v, hv with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

theorem State5x5.get_ofFn (f : Fin 5 → Fin 5 → UInt64) (x y : Fin 5) :
    (State5x5.ofFn f).get x y = f x y := by
  unfold State5x5.get State5x5.ofFn
  rw [State5x5.getRow_ofRows, Row5.get_ofFn]

private theorem stateXor_get (a b : State5x5) (x y : Fin 5) :
    (stateXor a b).get x y = a.get x y ^^^ b.get x y := by
  rcases y with ⟨yv, hyv⟩
  rcases x with ⟨xv, hxv⟩
  match yv, hyv, xv, hxv with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ => rfl

private theorem zeroState_get (x y : Fin 5) : zeroState.get x y = 0 := by
  rcases y with ⟨yv, hyv⟩
  rcases x with ⟨xv, hxv⟩
  match yv, hyv, xv, hxv with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ => rfl

/-! ## 3. Exact `θ` (Theta) Linear Column-Parity Diffusion -/

/-- Addition modulo 5 on `Fin 5` indices. -/
def mod5Add (a b : Fin 5) : Fin 5 :=
  ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by decide)⟩

/-- Column parity `C[x] = ⊕_{y=0..4} A[x, y]`. -/
def colParity (s : State5x5) (x : Fin 5) : UInt64 :=
  s.get x ⟨0, by decide⟩ ^^^
  s.get x ⟨1, by decide⟩ ^^^
  s.get x ⟨2, by decide⟩ ^^^
  s.get x ⟨3, by decide⟩ ^^^
  s.get x ⟨4, by decide⟩

/-- Theta column shift `D[x] = C[(x + 4) mod 5] ⊕ rotl64(C[(x + 1) mod 5], 1)`. -/
def thetaD (s : State5x5) (x : Fin 5) : UInt64 :=
  colParity s (mod5Add x ⟨4, by decide⟩) ^^^
  rotl64 (colParity s (mod5Add x ⟨1, by decide⟩)) 1

/-- Total 64-bit parity across all 25 lanes (`⊕_{x=0..4} C[x]`). -/
def totalParity (s : State5x5) : UInt64 :=
  colParity s ⟨0, by decide⟩ ^^^
  colParity s ⟨1, by decide⟩ ^^^
  colParity s ⟨2, by decide⟩ ^^^
  colParity s ⟨3, by decide⟩ ^^^
  colParity s ⟨4, by decide⟩

/-- FIPS-202 `θ` step mapping `A[x, y] ↦ A[x, y] ⊕ D[x]`. -/
def thetaStep (s : State5x5) : State5x5 :=
  let c0 := colParity s ⟨0, by decide⟩
  let c1 := colParity s ⟨1, by decide⟩
  let c2 := colParity s ⟨2, by decide⟩
  let c3 := colParity s ⟨3, by decide⟩
  let c4 := colParity s ⟨4, by decide⟩
  let d0 := c4 ^^^ rotl64 c1 1
  let d1 := c0 ^^^ rotl64 c2 1
  let d2 := c1 ^^^ rotl64 c3 1
  let d3 := c2 ^^^ rotl64 c4 1
  let d4 := c3 ^^^ rotl64 c0 1
  let dRow : Row5 := ⟨d0, d1, d2, d3, d4⟩
  ⟨Row5.xor s.r0 dRow, Row5.xor s.r1 dRow, Row5.xor s.r2 dRow,
   Row5.xor s.r3 dRow, Row5.xor s.r4 dRow⟩

private theorem u64_xor_comm (a b : UInt64) : a ^^^ b = b ^^^ a := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_xor, UInt64.toBitVec_xor, BitVec.xor_comm]

private theorem u64_xor_assoc (a b c : UInt64) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_xor, BitVec.xor_assoc]

private theorem u64_xor_self (a : UInt64) : a ^^^ a = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_xor, BitVec.xor_self]; rfl

private theorem u64_xor_zero (a : UInt64) : a ^^^ 0 = a := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_xor]
  exact BitVec.xor_zero

private theorem u64_zero_xor (a : UInt64) : 0 ^^^ a = a := by
  rw [u64_xor_comm, u64_xor_zero]

private theorem u64_xor4_rearrange (a b c d : UInt64) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [u64_xor_assoc, ← u64_xor_assoc b c d, u64_xor_comm b c,
      u64_xor_assoc c b d, ← u64_xor_assoc]

private theorem u64_xor5_linear (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : UInt64) :
    (a0 ^^^ b0) ^^^ (a1 ^^^ b1) ^^^ (a2 ^^^ b2) ^^^ (a3 ^^^ b3) ^^^ (a4 ^^^ b4) =
      (a0 ^^^ a1 ^^^ a2 ^^^ a3 ^^^ a4) ^^^ (b0 ^^^ b1 ^^^ b2 ^^^ b3 ^^^ b4) := by
  rw [u64_xor4_rearrange a0 b0 a1 b1]
  rw [u64_xor4_rearrange (a0 ^^^ a1) (b0 ^^^ b1) a2 b2]
  rw [u64_xor4_rearrange (a0 ^^^ a1 ^^^ a2) (b0 ^^^ b1 ^^^ b2) a3 b3]
  rw [u64_xor4_rearrange (a0 ^^^ a1 ^^^ a2 ^^^ a3) (b0 ^^^ b1 ^^^ b2 ^^^ b3) a4 b4]

private theorem u64_xor5_const_odd (a0 a1 a2 a3 a4 d : UInt64) :
    (a0 ^^^ d) ^^^ (a1 ^^^ d) ^^^ (a2 ^^^ d) ^^^ (a3 ^^^ d) ^^^ (a4 ^^^ d) =
      (a0 ^^^ a1 ^^^ a2 ^^^ a3 ^^^ a4) ^^^ d := by
  rw [u64_xor5_linear a0 a1 a2 a3 a4 d d d d d]
  rw [u64_xor_self, u64_zero_xor, u64_xor_self, u64_zero_xor]

theorem thetaStep_get (s : State5x5) (x y : Fin 5) :
    (thetaStep s).get x y = s.get x y ^^^ thetaD s x := by
  rcases y with ⟨yv, hyv⟩
  rcases x with ⟨xv, hxv⟩
  match yv, hyv, xv, hxv with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ =>
    simp only [thetaStep, thetaD, mod5Add, State5x5.get, State5x5.getRow, Row5.get, Row5.xor]

theorem colParity_xor (s1 s2 : State5x5) (x : Fin 5) :
    colParity (stateXor s1 s2) x = colParity s1 x ^^^ colParity s2 x := by
  unfold colParity
  simp only [stateXor_get]
  exact u64_xor5_linear _ _ _ _ _ _ _ _ _ _

theorem thetaD_xor (s1 s2 : State5x5) (x : Fin 5) :
    thetaD (stateXor s1 s2) x = thetaD s1 x ^^^ thetaD s2 x := by
  unfold thetaD
  rw [colParity_xor, colParity_xor, rotl64_xor, u64_xor4_rearrange]

theorem thetaStep_xor (s1 s2 : State5x5) :
    thetaStep (stateXor s1 s2) = stateXor (thetaStep s1) (thetaStep s2) := by
  apply State5x5.ext
  intro x y
  rw [thetaStep_get, stateXor_get, thetaD_xor, stateXor_get, thetaStep_get, thetaStep_get]
  exact u64_xor4_rearrange _ _ _ _

theorem thetaStep_zero : thetaStep zeroState = zeroState := by
  apply State5x5.ext
  intro x y
  rw [thetaStep_get, zeroState_get]
  have hc : ∀ z : Fin 5, colParity zeroState z = 0 := by
    intro z; unfold colParity; simp [zeroState_get]
  unfold thetaD
  rw [hc, hc, rotl64_zero_word]
  rfl

theorem thetaStep_colParity (s : State5x5) (x : Fin 5) :
    colParity (thetaStep s) x = colParity s x ^^^ thetaD s x := by
  unfold colParity
  simp only [thetaStep_get]
  exact u64_xor5_const_odd _ _ _ _ _ (thetaD s x)

theorem thetaStep_totalParity (s : State5x5) :
    totalParity (thetaStep s) = rotl64 (totalParity s) 1 := by
  unfold totalParity
  simp only [thetaStep_colParity]
  rw [u64_xor5_linear]
  let c0 := colParity s ⟨0, by decide⟩
  let c1 := colParity s ⟨1, by decide⟩
  let c2 := colParity s ⟨2, by decide⟩
  let c3 := colParity s ⟨3, by decide⟩
  let c4 := colParity s ⟨4, by decide⟩
  have hd :
      thetaD s ⟨0, by decide⟩ ^^^ thetaD s ⟨1, by decide⟩ ^^^
      thetaD s ⟨2, by decide⟩ ^^^ thetaD s ⟨3, by decide⟩ ^^^
      thetaD s ⟨4, by decide⟩ =
      (c0 ^^^ c1 ^^^ c2 ^^^ c3 ^^^ c4) ^^^
      rotl64 (c0 ^^^ c1 ^^^ c2 ^^^ c3 ^^^ c4) 1 := by
    have ht0 : thetaD s ⟨0, by decide⟩ = c4 ^^^ rotl64 c1 1 := rfl
    have ht1 : thetaD s ⟨1, by decide⟩ = c0 ^^^ rotl64 c2 1 := rfl
    have ht2 : thetaD s ⟨2, by decide⟩ = c1 ^^^ rotl64 c3 1 := rfl
    have ht3 : thetaD s ⟨3, by decide⟩ = c2 ^^^ rotl64 c4 1 := rfl
    have ht4 : thetaD s ⟨4, by decide⟩ = c3 ^^^ rotl64 c0 1 := rfl
    rw [ht0, ht1, ht2, ht3, ht4, u64_xor5_linear]
    have hpermC : c4 ^^^ c0 ^^^ c1 ^^^ c2 ^^^ c3 = c0 ^^^ c1 ^^^ c2 ^^^ c3 ^^^ c4 := by
      rw [u64_xor_assoc c4 c0 c1, u64_xor_assoc c4 (c0 ^^^ c1) c2,
          u64_xor_assoc c4 (c0 ^^^ c1 ^^^ c2) c3, u64_xor_comm c4]
    have hpermR :
        rotl64 c1 1 ^^^ rotl64 c2 1 ^^^ rotl64 c3 1 ^^^ rotl64 c4 1 ^^^ rotl64 c0 1 =
        rotl64 (c0 ^^^ c1 ^^^ c2 ^^^ c3 ^^^ c4) 1 := by
      simp only [rotl64_xor]
      rw [u64_xor_comm
        (rotl64 c1 1 ^^^ rotl64 c2 1 ^^^ rotl64 c3 1 ^^^ rotl64 c4 1) (rotl64 c0 1)]
      simp only [u64_xor_assoc]
    rw [hpermC, hpermR]
  change (c0 ^^^ c1 ^^^ c2 ^^^ c3 ^^^ c4) ^^^ _ = rotl64 (c0 ^^^ c1 ^^^ c2 ^^^ c3 ^^^ c4) 1
  rw [hd, ← u64_xor_assoc, u64_xor_self, u64_zero_xor]

theorem thetaStep_cpKernel_fixed (s : State5x5) (hker : ∀ x : Fin 5, colParity s x = 0) :
    thetaStep s = s := by
  apply State5x5.ext
  intro x y
  rw [thetaStep_get]
  unfold thetaD
  rw [hker, hker, rotl64_zero_word, u64_xor_zero, u64_xor_zero]

/-! ## 4. Exact `ρ` (Rho) Lane Rotation Bijection -/

/-- Exact FIPS-202 Table 2 cyclic left-rotation offsets `r[x, y] < 64`. -/
def rhoOffset (x y : Fin 5) : Nat :=
  match y.val, x.val with
  | 0, 0 => 0  | 0, 1 => 1  | 0, 2 => 62 | 0, 3 => 28 | 0, 4 => 27
  | 1, 0 => 36 | 1, 1 => 44 | 1, 2 => 6  | 1, 3 => 55 | 1, 4 => 20
  | 2, 0 => 3  | 2, 1 => 10 | 2, 2 => 43 | 2, 3 => 25 | 2, 4 => 39
  | 3, 0 => 41 | 3, 1 => 45 | 3, 2 => 15 | 3, 3 => 21 | 3, 4 => 8
  | _, 0 => 18 | _, 1 => 2  | _, 2 => 61 | _, 3 => 56 | _, _ => 14

/-- FIPS-202 `ρ` step applying lane-dependent left cyclic rotation `rotl64`. -/
def rhoStep (s : State5x5) : State5x5 :=
  State5x5.ofFn fun x y => rotl64 (s.get x y) (rhoOffset x y)

/-- Exact inverse of `rhoStep` using right cyclic rotation `rotr64`. -/
def rhoInv (s : State5x5) : State5x5 :=
  State5x5.ofFn fun x y => rotr64 (s.get x y) (rhoOffset x y)

theorem rhoOffset_lt_64 (x y : Fin 5) : rhoOffset x y < 64 := by
  rcases y with ⟨yv, hyv⟩
  rcases x with ⟨xv, hxv⟩
  match yv, hyv, xv, hxv with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ =>
    simp [rhoOffset]

theorem rhoStep_rhoInv (s : State5x5) : rhoStep (rhoInv s) = s := by
  apply State5x5.ext
  intro x y
  unfold rhoStep rhoInv
  rw [State5x5.get_ofFn, State5x5.get_ofFn, rotl64_rotr64]

theorem rhoInv_rhoStep (s : State5x5) : rhoInv (rhoStep s) = s := by
  apply State5x5.ext
  intro x y
  unfold rhoStep rhoInv
  rw [State5x5.get_ofFn, State5x5.get_ofFn, rotr64_rotl64]

theorem rhoStep_injective {s1 s2 : State5x5} (h : rhoStep s1 = rhoStep s2) : s1 = s2 := by
  have h1 := congrArg rhoInv h
  rwa [rhoInv_rhoStep, rhoInv_rhoStep] at h1

theorem rhoStep_xor (s1 s2 : State5x5) :
    rhoStep (stateXor s1 s2) = stateXor (rhoStep s1) (rhoStep s2) := by
  apply State5x5.ext
  intro x y
  unfold rhoStep
  rw [State5x5.get_ofFn, stateXor_get, stateXor_get,
      State5x5.get_ofFn, State5x5.get_ofFn, rotl64_xor]

theorem rhoStep_zero : rhoStep zeroState = zeroState := by
  apply State5x5.ext
  intro x y
  unfold rhoStep
  rw [State5x5.get_ofFn, zeroState_get, rotl64_zero_word]

/-! ## 5. Exact `π` (Pi) 5x5 Lane Permutation Bijection -/

/-- Source lane `(x + 3y mod 5, x)` mapped into `(x, y)` by `π`. -/
def piSrc (x y : Fin 5) : Fin 5 × Fin 5 :=
  (⟨(x.val + 3 * y.val) % 5, Nat.mod_lt _ (by decide)⟩, x)

/-- Destination lane `(y, 2x + 3y mod 5)` where `(x, y)` lands under `π` (inverse index map). -/
def piDst (x y : Fin 5) : Fin 5 × Fin 5 :=
  (y, ⟨(2 * x.val + 3 * y.val) % 5, Nat.mod_lt _ (by decide)⟩)

/-- FIPS-202 `π` step permuting the 25 lanes by `piSrc`. -/
def piStep (s : State5x5) : State5x5 :=
  State5x5.ofFn fun x y =>
    let p := piSrc x y
    s.get p.1 p.2

/-- Exact inverse of `piStep` using the inverse lane map `piDst`. -/
def piInv (s : State5x5) : State5x5 :=
  State5x5.ofFn fun x y =>
    let p := piDst x y
    s.get p.1 p.2

theorem piDst_piSrc (x y : Fin 5) :
    piDst (piSrc x y).1 (piSrc x y).2 = (x, y) := by
  rcases x with ⟨xv, hxv⟩
  rcases y with ⟨yv, hyv⟩
  unfold piDst piSrc
  simp only
  apply Prod.ext
  · rfl
  · apply Fin.ext
    dsimp only
    omega

theorem piSrc_piDst (x y : Fin 5) :
    piSrc (piDst x y).1 (piDst x y).2 = (x, y) := by
  rcases x with ⟨xv, hxv⟩
  rcases y with ⟨yv, hyv⟩
  unfold piSrc piDst
  simp only
  apply Prod.ext
  · apply Fin.ext
    dsimp only
    omega
  · rfl

theorem piStep_piInv (s : State5x5) : piStep (piInv s) = s := by
  apply State5x5.ext
  intro x y
  unfold piStep piInv
  rw [State5x5.get_ofFn, State5x5.get_ofFn]
  dsimp only
  have h := piDst_piSrc x y
  rw [h]

theorem piInv_piStep (s : State5x5) : piInv (piStep s) = s := by
  apply State5x5.ext
  intro x y
  unfold piStep piInv
  rw [State5x5.get_ofFn, State5x5.get_ofFn]
  dsimp only
  have h := piSrc_piDst x y
  rw [h]

theorem piStep_injective {s1 s2 : State5x5} (h : piStep s1 = piStep s2) : s1 = s2 := by
  have h1 := congrArg piInv h
  rwa [piInv_piStep, piInv_piStep] at h1

theorem piStep_xor (s1 s2 : State5x5) :
    piStep (stateXor s1 s2) = stateXor (piStep s1) (piStep s2) := by
  apply State5x5.ext
  intro x y
  unfold piStep
  rw [State5x5.get_ofFn, stateXor_get, stateXor_get, State5x5.get_ofFn, State5x5.get_ofFn]

theorem piStep_zero : piStep zeroState = zeroState := by
  apply State5x5.ext
  intro x y
  unfold piStep
  rw [State5x5.get_ofFn, zeroState_get, zeroState_get]

theorem piStep_origin_fixed (s : State5x5) :
    (piStep s).get ⟨0, by decide⟩ ⟨0, by decide⟩ =
      s.get ⟨0, by decide⟩ ⟨0, by decide⟩ := by
  unfold piStep
  rw [State5x5.get_ofFn]
  rfl

/-! ## 6. Exact `χ` (Chi) 5-Bit Nonlinear Bijection (`χ^4 = id`, `χ⁻¹ = χ^3`) on `(UInt64)^5` -/

/-- Single 5-bit slice of the nonlinear `χ` map over `Bool^5`. -/
structure Bits5 where
  /-- Bit 0 (`x = 0`) of the 5-bit slice. -/
  b0 : Bool
  /-- Bit 1 (`x = 1`) of the 5-bit slice. -/
  b1 : Bool
  /-- Bit 2 (`x = 2`) of the 5-bit slice. -/
  b2 : Bool
  /-- Bit 3 (`x = 3`) of the 5-bit slice. -/
  b3 : Bool
  /-- Bit 4 (`x = 4`) of the 5-bit slice. -/
  b4 : Bool
  deriving Repr, DecidableEq

/-- Single 5-bit slice transition of the nonlinear `χ` map over `Bits5`. -/
def chiBits (t : Bits5) : Bits5 :=
  { b0 := t.b0.xor ((!t.b1) && t.b2)
    b1 := t.b1.xor ((!t.b2) && t.b3)
    b2 := t.b2.xor ((!t.b3) && t.b4)
    b3 := t.b3.xor ((!t.b4) && t.b0)
    b4 := t.b4.xor ((!t.b0) && t.b1) }

private theorem chiBits_order_4 (t : Bits5) :
    chiBits (chiBits (chiBits (chiBits t))) = t := by
  cases t with
  | mk b0 b1 b2 b3 b4 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

/-- Nonlinear Keccak `χ` step on one 5-lane `Row5` (`(UInt64)^5`). -/
def chiRow (r : Row5) : Row5 :=
  { c0 := r.c0 ^^^ ((~~~ r.c1) &&& r.c2)
    c1 := r.c1 ^^^ ((~~~ r.c2) &&& r.c3)
    c2 := r.c2 ^^^ ((~~~ r.c3) &&& r.c4)
    c3 := r.c3 ^^^ ((~~~ r.c4) &&& r.c0)
    c4 := r.c4 ^^^ ((~~~ r.c0) &&& r.c1) }

/-- Explicit bitwise algebraic inverse of `chiRow`: since `χ` has exact order 4 on 5 bits,
    `chiRowInv = chiRow ∘ chiRow ∘ chiRow`. -/
def chiRowInv (r : Row5) : Row5 :=
  chiRow (chiRow (chiRow r))

private theorem u64_chi_lane_getLsbD (a b c : UInt64) (i : Nat) (hi : i < 64) :
    (a ^^^ ((~~~ b) &&& c)).toBitVec.getLsbD i =
      (a.toBitVec.getLsbD i).xor ((!(b.toBitVec.getLsbD i)) && (c.toBitVec.getLsbD i)) := by
  rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor,
      UInt64.toBitVec_and, BitVec.getLsbD_and,
      UInt64.toBitVec_not, BitVec.getLsbD_not]
  simp [hi]

theorem chiRow_order_4 (r : Row5) :
    chiRow (chiRow (chiRow (chiRow r))) = r := by
  cases r with
  | mk x0 x1 x2 x3 x4 =>
    have hbit : ∀ i : Nat, i < 64 →
        (Bits5.mk
          ((chiRow (chiRow (chiRow (chiRow ⟨x0, x1, x2, x3, x4⟩)))).c0.toBitVec.getLsbD i)
          ((chiRow (chiRow (chiRow (chiRow ⟨x0, x1, x2, x3, x4⟩)))).c1.toBitVec.getLsbD i)
          ((chiRow (chiRow (chiRow (chiRow ⟨x0, x1, x2, x3, x4⟩)))).c2.toBitVec.getLsbD i)
          ((chiRow (chiRow (chiRow (chiRow ⟨x0, x1, x2, x3, x4⟩)))).c3.toBitVec.getLsbD i)
          ((chiRow (chiRow (chiRow (chiRow ⟨x0, x1, x2, x3, x4⟩)))).c4.toBitVec.getLsbD i)) =
        (Bits5.mk
          (x0.toBitVec.getLsbD i) (x1.toBitVec.getLsbD i) (x2.toBitVec.getLsbD i)
          (x3.toBitVec.getLsbD i) (x4.toBitVec.getLsbD i)) := by
      intro i hi
      simp only [chiRow, u64_chi_lane_getLsbD _ _ _ i hi]
      exact chiBits_order_4 ⟨x0.toBitVec.getLsbD i, x1.toBitVec.getLsbD i,
        x2.toBitVec.getLsbD i, x3.toBitVec.getLsbD i, x4.toBitVec.getLsbD i⟩
    have hc0 : (chiRow (chiRow (chiRow (chiRow ⟨x0, x1, x2, x3, x4⟩)))).c0 = x0 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      exact congrArg Bits5.b0 (hbit i hi)
    have hc1 : (chiRow (chiRow (chiRow (chiRow ⟨x0, x1, x2, x3, x4⟩)))).c1 = x1 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      exact congrArg Bits5.b1 (hbit i hi)
    have hc2 : (chiRow (chiRow (chiRow (chiRow ⟨x0, x1, x2, x3, x4⟩)))).c2 = x2 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      exact congrArg Bits5.b2 (hbit i hi)
    have hc3 : (chiRow (chiRow (chiRow (chiRow ⟨x0, x1, x2, x3, x4⟩)))).c3 = x3 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      exact congrArg Bits5.b3 (hbit i hi)
    have hc4 : (chiRow (chiRow (chiRow (chiRow ⟨x0, x1, x2, x3, x4⟩)))).c4 = x4 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      exact congrArg Bits5.b4 (hbit i hi)
    cases hres : chiRow (chiRow (chiRow (chiRow ⟨x0, x1, x2, x3, x4⟩))) with
    | mk y0 y1 y2 y3 y4 =>
      rw [hres] at hc0 hc1 hc2 hc3 hc4
      dsimp only at hc0 hc1 hc2 hc3 hc4
      subst hc0; subst hc1; subst hc2; subst hc3; subst hc4; rfl

theorem chiRowInv_chiRow (r : Row5) : chiRowInv (chiRow r) = r :=
  chiRow_order_4 r

theorem chiRow_chiRowInv (r : Row5) : chiRow (chiRowInv r) = r :=
  chiRow_order_4 r

theorem chiRow_injective {r1 r2 : Row5} (h : chiRow r1 = chiRow r2) : r1 = r2 := by
  have h1 := congrArg chiRowInv h
  rwa [chiRowInv_chiRow, chiRowInv_chiRow] at h1

theorem chiRow_surjective (y : Row5) : ∃ x : Row5, chiRow x = y :=
  ⟨chiRowInv y, chiRow_chiRowInv y⟩

theorem chiRow_zero : chiRow Row5.zero = Row5.zero := by
  unfold chiRow Row5.zero
  decide

/-- Full 1600-bit `χ` step applying `chiRow` across all 5 rows. -/
def chiStep (s : State5x5) : State5x5 :=
  ⟨chiRow s.r0, chiRow s.r1, chiRow s.r2, chiRow s.r3, chiRow s.r4⟩

/-- Exact 1600-bit inverse of `chiStep`. -/
def chiStepInv (s : State5x5) : State5x5 :=
  ⟨chiRowInv s.r0, chiRowInv s.r1, chiRowInv s.r2, chiRowInv s.r3, chiRowInv s.r4⟩

theorem chiStepInv_chiStep (s : State5x5) : chiStepInv (chiStep s) = s := by
  cases s; simp only [chiStepInv, chiStep, chiRowInv_chiRow]

theorem chiStep_chiStepInv (s : State5x5) : chiStep (chiStepInv s) = s := by
  cases s; simp only [chiStepInv, chiStep, chiRow_chiRowInv]

theorem chiStep_injective {s1 s2 : State5x5} (h : chiStep s1 = chiStep s2) : s1 = s2 := by
  have h1 := congrArg chiStepInv h
  rwa [chiStepInv_chiStep, chiStepInv_chiStep] at h1

theorem chiStep_zero : chiStep zeroState = zeroState := by
  unfold chiStep zeroState
  simp only [chiRow_zero]

/-! ## 7. Exact `ι` (Iota) Involution and 24-Round RC Schedule Invariants -/

/-- FIPS-202 `ι` step XORing round constant `rc` into lane `(0, 0)` only. -/
def iotaStep (s : State5x5) (rc : UInt64) : State5x5 :=
  { s with r0 := { s.r0 with c0 := s.r0.c0 ^^^ rc } }

theorem iotaStep_involution (s : State5x5) (rc : UInt64) :
    iotaStep (iotaStep s rc) rc = s := by
  cases s with
  | mk r0 r1 r2 r3 r4 =>
    cases r0 with
    | mk c0 c1 c2 c3 c4 =>
      simp only [iotaStep]
      rw [u64_xor_assoc, u64_xor_self, u64_xor_zero]

theorem iotaStep_zero_rc (s : State5x5) : iotaStep s 0 = s := by
  cases s with
  | mk r0 r1 r2 r3 r4 =>
    cases r0 with
    | mk c0 c1 c2 c3 c4 =>
      simp only [iotaStep, u64_xor_zero]

theorem iotaStep_comm (s : State5x5) (rc1 rc2 : UInt64) :
    iotaStep (iotaStep s rc1) rc2 = iotaStep (iotaStep s rc2) rc1 := by
  cases s with
  | mk r0 r1 r2 r3 r4 =>
    cases r0 with
    | mk c0 c1 c2 c3 c4 =>
      simp only [iotaStep]
      rw [u64_xor_assoc, u64_xor_comm rc1 rc2, ← u64_xor_assoc]

theorem iotaStep_other_lanes (s : State5x5) (rc : UInt64) (x y : Fin 5)
    (h : x ≠ ⟨0, by decide⟩ ∨ y ≠ ⟨0, by decide⟩) :
    (iotaStep s rc).get x y = s.get x y := by
  rcases y with ⟨yv, hyv⟩
  rcases x with ⟨xv, hxv⟩
  match yv, hyv, xv, hxv with
  | 0, _, 0, _ =>
    rcases h with hx | hy
    · exact absurd rfl hx
    · exact absurd rfl hy
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ => rfl

theorem iotaStep_injective (rc : UInt64) {s1 s2 : State5x5}
    (h : iotaStep s1 rc = iotaStep s2 rc) : s1 = s2 := by
  have h1 := congrArg (fun s => iotaStep s rc) h
  rwa [iotaStep_involution, iotaStep_involution] at h1

/-- Exact 24-round `Keccak-f[1600]` round constants
    (FIPS-202 Section 3.2.5 / Ethereum Yellow Paper). -/
def keccakRC (r : Fin 24) : UInt64 :=
  match r.val with
  | 0  => 0x0000000000000001
  | 1  => 0x0000000000008082
  | 2  => 0x800000000000808a
  | 3  => 0x8000000080008000
  | 4  => 0x000000000000808b
  | 5  => 0x0000000080000001
  | 6  => 0x8000000080008081
  | 7  => 0x8000000000008009
  | 8  => 0x000000000000008a
  | 9  => 0x0000000000000088
  | 10 => 0x0000000080008009
  | 11 => 0x000000008000000a
  | 12 => 0x000000008000808b
  | 13 => 0x800000000000008b
  | 14 => 0x8000000000008089
  | 15 => 0x8000000000008003
  | 16 => 0x8000000000008002
  | 17 => 0x8000000000000080
  | 18 => 0x000000000000800a
  | 19 => 0x800000008000000a
  | 20 => 0x8000000080008081
  | 21 => 0x8000000000008080
  | 22 => 0x0000000080000001
  | _  => 0x8000000080008008

theorem keccakRC_endpoints :
    keccakRC ⟨0, by decide⟩ = 0x0000000000000001 ∧
    keccakRC ⟨23, by decide⟩ = 0x8000000080008008 :=
  ⟨rfl, rfl⟩

theorem keccakRC_ne_zero (r : Fin 24) : keccakRC r ≠ 0 := by
  rcases r with ⟨v, hv⟩
  match v, hv with
  | 0, _  | 1, _  | 2, _  | 3, _  | 4, _  | 5, _
  | 6, _  | 7, _  | 8, _  | 9, _  | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _
  | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ =>
    unfold keccakRC; dsimp only; decide
  | _ + 24, hv => exact absurd hv (by omega)

/-- Single `Keccak-f[1600]` round `ι ∘ χ ∘ π ∘ ρ ∘ θ`. -/
def keccakRound (s : State5x5) (rc : UInt64) : State5x5 :=
  iotaStep (chiStep (piStep (rhoStep (thetaStep s)))) rc

theorem keccakRound_zero_breaks_symmetry (r : Fin 24) :
    keccakRound zeroState (keccakRC r) ≠ zeroState := by
  unfold keccakRound
  rw [thetaStep_zero, rhoStep_zero, piStep_zero, chiStep_zero]
  intro heq
  have h00 := congrArg (fun st => st.get ⟨0, by decide⟩ ⟨0, by decide⟩) heq
  change (0 : UInt64) ^^^ keccakRC r = 0 at h00
  rw [u64_zero_xor] at h00
  exact keccakRC_ne_zero r h00

/-- Structurally recursive 24-round `Keccak-f[1600]` helper. -/
def keccakF1600Aux : Nat → State5x5 → State5x5
  | 0, s => s
  | k + 1, s =>
    let idx := 24 - (k + 1)
    if h : idx < 24 then
      keccakF1600Aux k (keccakRound s (keccakRC ⟨idx, h⟩))
    else s

/-- Full 24-round `Keccak-f[1600]` permutation. -/
def keccakF1600 (s : State5x5) : State5x5 :=
  keccakF1600Aux 24 s

theorem keccakF1600_deterministic {s1 s2 : State5x5} (h : s1 = s2) :
    keccakF1600 s1 = keccakF1600 s2 :=
  congrArg keccakF1600 h

/-! ## 8. Ethereum Keccak-256 (`0x01`) vs. NIST SHA3-256 (`0x06`) Domain-Padding Separation -/

/-- Rate in bytes for 256-bit Keccak/SHA3 sponge (`r = 1088 bits = 136 bytes`). -/
def keccak256Rate : Nat := 136

/-- Ethereum Yellow Paper Keccak-256 domain padding byte (`0x01`). -/
def ethKeccakDS : UInt8 := 0x01

/-- NIST FIPS-202 SHA3-256 domain padding byte (`0x06`). -/
def nistSha3DS : UInt8 := 0x06

/-- Final pad10*1 terminator bit in the last byte of the final rate block (`0x80`). -/
def padFinalBit : UInt8 := 0x80

/-- Generalized `pad10*1` byte padding for rate `136` and domain separator `ds`. -/
def pad101 (ds : UInt8) (msg : List UInt8) : List UInt8 :=
  let rem := msg.length % keccak256Rate
  let padLen := keccak256Rate - rem
  if padLen = 1 then
    msg ++ [ds ||| padFinalBit]
  else
    msg ++ [ds] ++ List.replicate (padLen - 2) 0x00 ++ [padFinalBit]

/-- Ethereum Keccak-256 padding (`ds = 0x01`). -/
def ethPad (msg : List UInt8) : List UInt8 := pad101 ethKeccakDS msg

/-- NIST FIPS-202 SHA3-256 padding (`ds = 0x06`). -/
def sha3Pad (msg : List UInt8) : List UInt8 := pad101 nistSha3DS msg

theorem pad101_length_exact (ds : UInt8) (msg : List UInt8) :
    (pad101 ds msg).length = msg.length + (keccak256Rate - msg.length % keccak256Rate) := by
  unfold pad101 keccak256Rate
  dsimp only
  have hrem : msg.length % 136 < 136 := Nat.mod_lt _ (by decide)
  split
  · simp; omega
  · simp; omega

theorem pad101_length_pos (ds : UInt8) (msg : List UInt8) :
    0 < (pad101 ds msg).length := by
  rw [pad101_length_exact]
  unfold keccak256Rate
  have hrem : msg.length % 136 < 136 := Nat.mod_lt _ (by decide)
  omega

theorem pad101_length_mod_136 (ds : UInt8) (msg : List UInt8) :
    (pad101 ds msg).length % keccak256Rate = 0 := by
  rw [pad101_length_exact]
  unfold keccak256Rate
  have hrem : msg.length % 136 < 136 := Nat.mod_lt _ (by decide)
  omega

theorem pad101_prefix_eq (ds : UInt8) (msg : List UInt8) :
    (pad101 ds msg).take msg.length = msg := by
  unfold pad101
  dsimp only
  split
  · rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  · rw [List.append_assoc, List.append_assoc,
        List.take_append_of_le_length (Nat.le_refl _), List.take_length]

theorem pad101_boundary_byte (ds : UInt8) (msg : List UInt8) :
    (pad101 ds msg)[msg.length]? =
      some (if msg.length % 136 = 135 then ds ||| 0x80 else ds) := by
  unfold pad101 keccak256Rate padFinalBit
  dsimp only
  have hrem : msg.length % 136 < 136 := Nat.mod_lt _ (by decide)
  by_cases h135 : msg.length % 136 = 135
  · simp only [h135, ↓reduceIte]
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp
  · have hne : 136 - msg.length % 136 ≠ 1 := by omega
    simp only [hne, ↓reduceIte, h135]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
    simp

/-- Domain-Separation Theorem: Ethereum Keccak-256 (`0x01`) and NIST SHA3-256 (`0x06`)
    produce strictly distinct padded byte streams on every message of any length
    (covering the `len % 136 = 135` boundary as well as multi-byte padding). -/
theorem ethPad_ne_sha3Pad (msg : List UInt8) : ethPad msg ≠ sha3Pad msg := by
  intro heq
  have hb := congrArg (fun xs => xs[msg.length]?) heq
  unfold ethPad sha3Pad ethKeccakDS nistSha3DS at hb
  rw [pad101_boundary_byte, pad101_boundary_byte] at hb
  by_cases h135 : msg.length % 136 = 135
  · simp only [h135, ↓reduceIte] at hb
    exact absurd hb (by decide)
  · simp only [h135, ↓reduceIte] at hb
    exact absurd hb (by decide)

private theorem pad101_last_byte (ds : UInt8) (msg : List UInt8) :
    (pad101 ds msg)[(pad101 ds msg).length - 1]? =
      some (if msg.length % 136 = 135 then ds ||| 0x80 else 0x80) := by
  rw [pad101_length_exact]
  unfold pad101 keccak256Rate padFinalBit
  dsimp only
  have hrem : msg.length % 136 < 136 := Nat.mod_lt _ (by decide)
  by_cases h135 : msg.length % 136 = 135
  · simp only [h135, ↓reduceIte]
    have hidx : msg.length + (136 - 135) - 1 = msg.length := by omega
    rw [hidx, List.getElem?_append_right (Nat.le_refl _)]
    simp
  · have hne : 136 - msg.length % 136 ≠ 1 := by omega
    simp only [hne, ↓reduceIte, h135]
    have hlen : (msg ++ [ds] ++ List.replicate (136 - msg.length % 136 - 2) 0x00).length =
        msg.length + (136 - msg.length % 136) - 1 := by
      simp; omega
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl

private theorem pad101_interior_zero (ds : UInt8) (msg : List UInt8) (j : Nat)
    (hlo : msg.length < j) (hhi : j < (pad101 ds msg).length - 1) :
    (pad101 ds msg)[j]? = some 0x00 := by
  rw [pad101_length_exact] at hhi
  unfold pad101 keccak256Rate padFinalBit at *
  dsimp only at *
  have hrem : msg.length % 136 < 136 := Nat.mod_lt _ (by decide)
  have hne : 136 - msg.length % 136 ≠ 1 := by omega
  simp only [hne, ↓reduceIte]
  have hlen1 :
      j < (msg ++ [ds] ++ List.replicate (136 - msg.length % 136 - 2) 0x00).length := by
    simp; omega
  have hlen2 : (msg ++ [ds]).length ≤ j := by simp; omega
  rw [List.getElem?_append_left hlen1, List.getElem?_append_right hlen2, List.getElem?_replicate]
  have hsub : j - (msg ++ [ds]).length < 136 - msg.length % 136 - 2 := by
    simp only [List.length_append, List.length_singleton]; omega
  split
  · rfl
  · rename_i hneg; exact absurd hsub hneg

/-- Unconditional `pad10*1` injectivity for any valid domain separator
    (`ds ≠ 0`, `ds ||| 0x80 ≠ 0x80`, covering both Ethereum `0x01` and NIST SHA3 `0x06`). -/
theorem pad101_injective (ds : UInt8) (hds_ne : ds ≠ 0x00) (hds_hi : ds ||| 0x80 ≠ 0x80)
    {m1 m2 : List UInt8} (h : pad101 ds m1 = pad101 ds m2) : m1 = m2 := by
  have hlen_eq : (pad101 ds m1).length = (pad101 ds m2).length := congrArg List.length h
  have hlen_lt_contradiction : ∀ a b : List UInt8,
      pad101 ds a = pad101 ds b → a.length < b.length → False := by
    intro a b hab hlt
    have hL : (pad101 ds a).length = (pad101 ds b).length := congrArg List.length hab
    have hLa := pad101_length_exact ds a
    have hLb := pad101_length_exact ds b
    have hra : a.length % 136 < 136 := Nat.mod_lt _ (by decide)
    have hrb : b.length % 136 < 136 := Nat.mod_lt _ (by decide)
    unfold keccak256Rate at hLa hLb
    have hne_a135 : a.length % 136 ≠ 135 := by omega
    by_cases hb135 : b.length % 136 = 135
    · have hlast := congrArg (fun xs => xs[(pad101 ds a).length - 1]?) hab
      rw [pad101_last_byte, hL, pad101_last_byte] at hlast
      simp only [hne_a135, hb135, ↓reduceIte] at hlast
      have h80 : (0x80 : UInt8) = ds ||| 0x80 := Option.some.inj hlast
      exact hds_hi h80.symm
    · have hmid := congrArg (fun xs => xs[b.length]?) hab
      rw [pad101_interior_zero ds a b.length hlt (by omega),
          pad101_boundary_byte] at hmid
      simp only [hb135, ↓reduceIte] at hmid
      have h0 : (0x00 : UInt8) = ds := Option.some.inj hmid
      exact hds_ne h0.symm
  have hmlen : m1.length = m2.length := by
    by_cases h1 : m1.length < m2.length
    · exact absurd (hlen_lt_contradiction m1 m2 h h1) id
    · by_cases h2 : m2.length < m1.length
      · exact absurd (hlen_lt_contradiction m2 m1 h.symm h2) id
      · omega
  have ht := congrArg (fun xs => xs.take m1.length) h
  rw [pad101_prefix_eq, hmlen, pad101_prefix_eq] at ht
  exact ht

theorem ethPad_injective {m1 m2 : List UInt8} (h : ethPad m1 = ethPad m2) : m1 = m2 :=
  pad101_injective ethKeccakDS (by decide) (by decide) h

theorem sha3Pad_injective {m1 m2 : List UInt8} (h : sha3Pad m1 = sha3Pad m2) : m1 = m2 :=
  pad101_injective nistSha3DS (by decide) (by decide) h

/-! ## 9. Executable Ethereum `keccak256` and NIST `sha3256` Sponge Construction -/

/-- Decode 8 bytes little-endian into one `UInt64` lane. -/
def bytes8ToLaneLE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 |||
  (b1.toUInt64 <<< 8) |||
  (b2.toUInt64 <<< 16) |||
  (b3.toUInt64 <<< 24) |||
  (b4.toUInt64 <<< 32) |||
  (b5.toUInt64 <<< 40) |||
  (b6.toUInt64 <<< 48) |||
  (b7.toUInt64 <<< 56)

/-- Encode one `UInt64` lane into 8 little-endian bytes. -/
@[expose] def laneToBytes8LE (w : UInt64) : List UInt8 :=
  [ w.toUInt8,
    (w >>> 8).toUInt8,
    (w >>> 16).toUInt8,
    (w >>> 24).toUInt8,
    (w >>> 32).toUInt8,
    (w >>> 40).toUInt8,
    (w >>> 48).toUInt8,
    (w >>> 56).toUInt8 ]

theorem laneToBytes8LE_length (w : UInt64) : (laneToBytes8LE w).length = 8 := rfl

private def readLaneFromBlock (blk : List UInt8) (laneIdx : Nat) : UInt64 :=
  let off := 8 * laneIdx
  bytes8ToLaneLE
    (blk.getD off 0) (blk.getD (off + 1) 0) (blk.getD (off + 2) 0) (blk.getD (off + 3) 0)
    (blk.getD (off + 4) 0) (blk.getD (off + 5) 0) (blk.getD (off + 6) 0) (blk.getD (off + 7) 0)

/-- XOR one 136-byte (17-lane) rate block into the `5 x 5` Keccak state and apply
    `Keccak-f[1600]`. -/
def absorbOneBlock (s : State5x5) (blk : List UInt8) : State5x5 :=
  let r0' : Row5 :=
    ⟨s.r0.c0 ^^^ readLaneFromBlock blk 0,
     s.r0.c1 ^^^ readLaneFromBlock blk 1,
     s.r0.c2 ^^^ readLaneFromBlock blk 2,
     s.r0.c3 ^^^ readLaneFromBlock blk 3,
     s.r0.c4 ^^^ readLaneFromBlock blk 4⟩
  let r1' : Row5 :=
    ⟨s.r1.c0 ^^^ readLaneFromBlock blk 5,
     s.r1.c1 ^^^ readLaneFromBlock blk 6,
     s.r1.c2 ^^^ readLaneFromBlock blk 7,
     s.r1.c3 ^^^ readLaneFromBlock blk 8,
     s.r1.c4 ^^^ readLaneFromBlock blk 9⟩
  let r2' : Row5 :=
    ⟨s.r2.c0 ^^^ readLaneFromBlock blk 10,
     s.r2.c1 ^^^ readLaneFromBlock blk 11,
     s.r2.c2 ^^^ readLaneFromBlock blk 12,
     s.r2.c3 ^^^ readLaneFromBlock blk 13,
     s.r2.c4 ^^^ readLaneFromBlock blk 14⟩
  let r3' : Row5 :=
    ⟨s.r3.c0 ^^^ readLaneFromBlock blk 15,
     s.r3.c1 ^^^ readLaneFromBlock blk 16,
     s.r3.c2, s.r3.c3, s.r3.c4⟩
  keccakF1600 ⟨r0', r1', r2', r3', s.r4⟩

/-- Structurally recursive block absorption over `n` 136-byte blocks. -/
def absorbBlocksAux : Nat → State5x5 → List UInt8 → State5x5
  | 0, s, _ => s
  | n + 1, s, rest =>
    absorbBlocksAux n (absorbOneBlock s (rest.take keccak256Rate)) (rest.drop keccak256Rate)

/-- Squeeze the first 32 bytes (4 little-endian `UInt64` lanes) from `r0`. -/
def squeeze32 (s : State5x5) : List UInt8 :=
  laneToBytes8LE s.r0.c0 ++
  laneToBytes8LE s.r0.c1 ++
  laneToBytes8LE s.r0.c2 ++
  laneToBytes8LE s.r0.c3

theorem squeeze32_length (s : State5x5) : (squeeze32 s).length = 32 := by
  unfold squeeze32 laneToBytes8LE
  rfl

/-- Generalized 256-bit Keccak sponge (`r = 136`, `c = 64`, 24-round `Keccak-f[1600]`). -/
def keccakSponge256 (ds : UInt8) (msg : List UInt8) : List UInt8 :=
  let padded := pad101 ds msg
  let nBlocks := padded.length / keccak256Rate
  squeeze32 (absorbBlocksAux nBlocks zeroState padded)

/-- Official Ethereum `Keccak-256` (`ds = 0x01`). -/
def keccak256 (msg : List UInt8) : List UInt8 :=
  keccakSponge256 ethKeccakDS msg

/-- Official NIST FIPS-202 `SHA3-256` (`ds = 0x06`). -/
def sha3256 (msg : List UInt8) : List UInt8 :=
  keccakSponge256 nistSha3DS msg

/-- Ethereum 4-byte ABI function selector (`keccak256(sig)[0..4]`). -/
def ethSelector4 (sig : List UInt8) : List UInt8 :=
  (keccak256 sig).take 4

theorem keccak256_length (msg : List UInt8) : (keccak256 msg).length = 32 :=
  squeeze32_length _

theorem sha3256_length (msg : List UInt8) : (sha3256 msg).length = 32 :=
  squeeze32_length _

theorem ethSelector4_length (sig : List UInt8) : (ethSelector4 sig).length = 4 := by
  unfold ethSelector4
  rw [List.length_take, keccak256_length]
  rfl

theorem keccak256_deterministic {m1 m2 : List UInt8} (h : m1 = m2) :
    keccak256 m1 = keccak256 m2 :=
  congrArg keccak256 h

end Papers.keccak_f1600_domain_separation
