/-
Copyright (c) 2026 Haris Mekic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haris Mekic
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.Ring

/-!
# Papers.real_clifford_fierz_crossing.CliffordGenerators

The integer matrices `cliffordGen m a` realize the split-signature generator relations
in dimension `2^m`. For `m ≥ 1` we prove signed-permutation support, the square and transpose
laws, pairwise anticommutation of distinct generators, and `γ_aᵀ γ_a = I`.

The Pauli tensor sum reconstructs `2^m · SWAP` for all `m`. The signed blade-to-Pauli
bijection and pseudoscalar index are checked for `m = 1, 2, 3`. We verify conjugation
by the intertwiners for `m = 1, 2` and the square and symmetry of the third intertwiner.
-/

@[expose] public section

namespace Papers.real_clifford_fierz_crossing.CliffordGenerators

open scoped BigOperators Matrix Kronecker

/-! ### 1. Exact Finite Integer Sums, `2 × 2` Matrices and Kronecker Products -/

private theorem sum_range_blocks (n d : Nat) (f : Nat → Int) :
    (∑ j ∈ Finset.range (n * d), f j) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range d, f (i * d + j) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Separate consecutive even and odd indices in a sum. -/
theorem sum_range_double (n : Nat) (f : Nat → Int) :
    (∑ j ∈ Finset.range (n * 2), f j) =
      ∑ k ∈ Finset.range n, (f (k * 2) + f (k * 2 + 1)) := by
  rw [sum_range_blocks]
  simp [Finset.sum_range_succ]

/-- Exact `SWAP` 4-tensor: `SWAP[x, y, u, v] = δ_{x,v} δ_{y,u}`. -/
def swapTensor (x y u v : Nat) : Int :=
  if x = v ∧ y = u then 1 else 0

/-- Predicate asserting an entry belongs to `{-1, 0, +1}`. -/
def isSignedEntry (z : Int) : Prop :=
  z = -1 ∨ z = 0 ∨ z = 1

theorem isSignedEntry_mul {a b : Int} (ha : isSignedEntry a) (hb : isSignedEntry b) :
    isSignedEntry (a * b) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [isSignedEntry]

private theorem isSignedEntry_one_apply {N : Nat} (i j : Fin N) :
    isSignedEntry ((1 : Matrix (Fin N) (Fin N) Int) i j) := by
  rw [Matrix.one_apply]
  split <;> simp [isSignedEntry]

/-! ### 2. Exact `2 × 2` Split Real Pauli/Clifford Base `{I, X, Z, J}` -/

/-- `2 × 2` Pauli-X matrix `[[0, 1], [1, 0]]` (`X^2 = +I`). -/
def matX : Matrix (Fin 2) (Fin 2) Int := !![0, 1; 1, 0]

/-- `2 × 2` Pauli-Z matrix `[[1, 0], [0, -1]]` (`Z^2 = +I`). -/
def matZ : Matrix (Fin 2) (Fin 2) Int := !![1, 0; 0, -1]

/-- `2 × 2` Symplectic `J` matrix `[[0, -1], [1, 0]]` (`J^2 = -I`, `J^T = -J`). -/
def matJ : Matrix (Fin 2) (Fin 2) Int := !![0, -1; 1, 0]

theorem matX_sq : matX * matX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem matZ_sq : matZ * matZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem matJ_sq : matJ * matJ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem matXZ_anticomm : matX * matZ + matZ * matX = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem matXJ_anticomm : matX * matJ + matJ * matX = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem matZJ_anticomm : matZ * matJ + matJ * matZ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem matX_trans : matXᵀ = matX := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem matZ_trans : matZᵀ = matZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem matJ_trans : matJᵀ = -matJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem matXZJ_eq_neg_id : matX * matZ * matJ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matX, matZ, matJ, Matrix.mul_apply, Fin.sum_univ_two]

theorem base_entries_signed (i j : Fin 2) :
    isSignedEntry ((1 : Matrix (Fin 2) (Fin 2) Int) i j) ∧
      isSignedEntry (matX i j) ∧ isSignedEntry (matZ i j) ∧
        isSignedEntry (matJ i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [isSignedEntry, matX, matZ, matJ]

private theorem matX_entry (p q : Fin 2) :
    matX p q = if q.val = 1 - p.val then 1 else 0 := by
  fin_cases p <;> fin_cases q <;> decide

private theorem matZ_entry (p q : Fin 2) :
    matZ p q = if p = q then (if p.val = 0 then 1 else -1) else 0 := by
  fin_cases p <;> fin_cases q <;> decide

private theorem matJ_entry (p q : Fin 2) :
    matJ p q = if q.val = 1 - p.val then (if p.val = 0 then -1 else 1) else 0 := by
  fin_cases p <;> fin_cases q <;> decide

/-- Reindex Mathlib's Kronecker product in the order `(i, j) ↦ 2 * i + j`. -/
def kron2 {R : Type*} [Mul R] {N : Nat} (A : Matrix (Fin N) (Fin N) R)
    (B : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin (N * 2)) (Fin (N * 2)) R :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)

theorem kron2_apply {N : Nat} (A : Matrix (Fin N) (Fin N) Int) (B : Matrix (Fin 2) (Fin 2) Int)
    (i j : Fin (N * 2)) :
    kron2 A B i j = A i.divNat j.divNat * B i.modNat j.modNat := rfl

/-- **Universal Kronecker Mixed-Product Law**: `(A ⊗ C)(B ⊗ D) = (AB) ⊗ (CD)` for all `N`. -/
theorem kron2_mul {N : Nat} (A B : Matrix (Fin N) (Fin N) Int)
    (C D : Matrix (Fin 2) (Fin 2) Int) :
    kron2 A C * kron2 B D = kron2 (A * B) (C * D) := by
  unfold kron2
  rw [Matrix.mul_kronecker_mul]
  exact ((Matrix.reindexRingEquiv Int finProdFinEquiv).map_mul (A ⊗ₖ C) (B ⊗ₖ D)).symm

theorem kron2_one {N : Nat} :
    kron2 (1 : Matrix (Fin N) (Fin N) Int) (1 : Matrix (Fin 2) (Fin 2) Int) =
      (1 : Matrix (Fin (N * 2)) (Fin (N * 2)) Int) := by
  rw [kron2, Matrix.one_kronecker_one]
  exact (Matrix.reindexRingEquiv Int finProdFinEquiv).map_one

theorem kron2_smul_left {N : Nat} (c : Int) (A : Matrix (Fin N) (Fin N) Int)
    (B : Matrix (Fin 2) (Fin 2) Int) :
    kron2 (c • A) B = c • kron2 A B := by
  unfold kron2
  rw [Matrix.smul_kronecker]
  rfl

theorem kron2_smul_right {N : Nat} (c : Int) (A : Matrix (Fin N) (Fin N) Int)
    (B : Matrix (Fin 2) (Fin 2) Int) :
    kron2 A (c • B) = c • kron2 A B := by
  unfold kron2
  rw [Matrix.kronecker_smul]
  rfl

theorem kron2_trans {N : Nat} (A : Matrix (Fin N) (Fin N) Int)
    (B : Matrix (Fin 2) (Fin 2) Int) :
    (kron2 A B)ᵀ = kron2 Aᵀ Bᵀ := rfl

/-! ### Reindexing for the recursion

The recursive matrices use `Fin (2 ^ (m + 1))`. This specialization lets `rw` match
these types without unfolding the power in every induction step.
-/

/-- Power-typed Kronecker product `A ⊗ B : Matrix (Fin (2^(m+1)))` for
    `A : Matrix (Fin (2^m))` and `B` a `2 × 2` matrix. -/
def kron2p (m : Nat) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) Int)
    (B : Matrix (Fin 2) (Fin 2) Int) :
    Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) Int :=
  kron2 A B

theorem kron2p_mul (m : Nat) (A B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) Int)
    (C D : Matrix (Fin 2) (Fin 2) Int) :
    kron2p m A C * kron2p m B D = kron2p m (A * B) (C * D) :=
  kron2_mul A B C D

theorem kron2p_smul_left (m : Nat) (c : Int) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) Int)
    (B : Matrix (Fin 2) (Fin 2) Int) :
    kron2p m (c • A) B = c • kron2p m A B :=
  kron2_smul_left c A B

theorem kron2p_smul_right (m : Nat) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) Int)
    (c : Int) (B : Matrix (Fin 2) (Fin 2) Int) :
    kron2p m A (c • B) = c • kron2p m A B :=
  kron2_smul_right c A B

theorem kron2p_one (m : Nat) :
    kron2p m (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) Int) (1 : Matrix (Fin 2) (Fin 2) Int) =
      (1 : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) Int) :=
  kron2_one (N := 2 ^ m)

theorem kron2p_add_left (m : Nat) (A A' : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) Int)
    (B : Matrix (Fin 2) (Fin 2) Int) :
    kron2p m (A + A') B = kron2p m A B + kron2p m A' B := by
  unfold kron2p kron2
  rw [Matrix.add_kronecker]
  rfl

theorem kron2p_add_right (m : Nat) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) Int)
    (B B' : Matrix (Fin 2) (Fin 2) Int) :
    kron2p m A (B + B') = kron2p m A B + kron2p m A B' := by
  unfold kron2p kron2
  rw [Matrix.kronecker_add]
  rfl

theorem kron2p_neg_right (m : Nat) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) Int)
    (B : Matrix (Fin 2) (Fin 2) Int) :
    kron2p m A (-B) = -kron2p m A B := by
  simpa using kron2p_smul_right m A (-1) B

theorem kron2p_zero_left (m : Nat) (B : Matrix (Fin 2) (Fin 2) Int) :
    kron2p m (0 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) Int) B = 0 := by
  rw [kron2p, kron2, Matrix.zero_kronecker]
  rfl

theorem kron2p_zero_right (m : Nat) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) Int) :
    kron2p m A (0 : Matrix (Fin 2) (Fin 2) Int) = 0 := by
  rw [kron2p, kron2, Matrix.kronecker_zero]
  rfl

theorem kron2p_trans (m : Nat) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) Int)
    (B : Matrix (Fin 2) (Fin 2) Int) :
    (kron2p m A B)ᵀ = kron2p m Aᵀ Bᵀ := rfl

theorem kron2p_apply_div (m : Nat) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) Int)
    (B : Matrix (Fin 2) (Fin 2) Int) (i j : Fin (2 ^ (m + 1))) :
    kron2p m A B i j = A i.divNat j.divNat * B i.modNat j.modNat := rfl

/-! ### 3. Universal Split Real Clifford Algebra `Cl_{m+1, m}(ℝ)` Generators (ALL `m ≥ 1`) -/

/-- Exact split signature of generator `a`: `+1` for `a = 0` or odd `a`, `-1` for even `a ≥ 2`. -/
def cliffordSign (a : Nat) : Int :=
  if a = 0 ∨ a % 2 = 1 then 1 else -1

/-- Integer matrices representing the `2m + 1` split-signature Clifford generators. -/
def cliffordGen : (m : Nat) → Nat → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) Int
  | 0, _ => 0
  | 1, a =>
      if a = 0 then matX
      else if a = 1 then matZ
      else if a = 2 then matJ
      else 0
  | m + 2, a =>
      if a < 2 * (m + 1) + 1 then kron2p (m + 1) (cliffordGen (m + 1) a) matZ
      else if a = 2 * (m + 1) + 1 then
        kron2p (m + 1) (1 : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) Int) matX
      else if a = 2 * (m + 1) + 2 then
        kron2p (m + 1) (1 : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) Int) matJ
      else 0

private theorem cliffordGen_step_lt (r a : Nat) (h : a < 2 * (r + 1) + 1) :
    cliffordGen (r + 2) a = kron2p (r + 1) (cliffordGen (r + 1) a) matZ := by
  rw [cliffordGen]
  exact ite_eq_left h

private theorem cliffordGen_step_eq1 (r : Nat) :
    cliffordGen (r + 2) (2 * (r + 1) + 1) =
      kron2p (r + 1) (1 : Matrix (Fin (2 ^ (r + 1))) (Fin (2 ^ (r + 1))) Int) matX := by
  have h1 : ¬ (2 * (r + 1) + 1 < 2 * (r + 1) + 1) := by omega
  rw [cliffordGen]
  exact (ite_eq_right h1).trans (ite_eq_left rfl)

private theorem cliffordGen_step_eq2 (r : Nat) :
    cliffordGen (r + 2) (2 * (r + 1) + 2) =
      kron2p (r + 1) (1 : Matrix (Fin (2 ^ (r + 1))) (Fin (2 ^ (r + 1))) Int) matJ := by
  have h1 : ¬ (2 * (r + 1) + 2 < 2 * (r + 1) + 1) := by omega
  have h2 : ¬ (2 * (r + 1) + 2 = 2 * (r + 1) + 1) := by omega
  rw [cliffordGen]
  exact (ite_eq_right h1).trans ((ite_eq_right h2).trans (ite_eq_left rfl))

private theorem cliffordSign_odd (r : Nat) : cliffordSign (2 * (r + 1) + 1) = 1 := by
  unfold cliffordSign
  have h : (2 * (r + 1) + 1) % 2 = 1 := by omega
  simp [h]

private theorem cliffordSign_even_ge2 (r : Nat) : cliffordSign (2 * (r + 1) + 2) = -1 := by
  unfold cliffordSign
  simp

theorem cliffordSign_sq (a : Nat) : cliffordSign a * cliffordSign a = 1 := by
  unfold cliffordSign
  split <;> decide

/-- **Universal Signed-Entry Theorem (ALL `m ≥ 1`)**:
    Every entry of every generator `γ_a` of `Cl_{m+1, m}` lies strictly in `{-1, 0, +1}`. -/
theorem cliffordGen_entry_in_pm1_zero (m a : Nat) (i j : Fin (2 ^ m)) :
    isSignedEntry (cliffordGen m a i j) := by
  induction m generalizing a with
  | zero =>
    change isSignedEntry ((0 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) Int) i j)
    simp [isSignedEntry]
  | succ k ih =>
    cases k with
    | zero =>
      by_cases h0 : a = 0
      · subst h0
        change isSignedEntry (matX i j)
        exact (base_entries_signed i j).2.1
      · by_cases h1 : a = 1
        · subst h1
          change isSignedEntry (matZ i j)
          exact (base_entries_signed i j).2.2.1
        · by_cases h2 : a = 2
          · subst h2
            change isSignedEntry (matJ i j)
            exact (base_entries_signed i j).2.2.2
          · have hz : cliffordGen 1 a = 0 := by
              rw [cliffordGen]
              exact (ite_eq_right h0).trans ((ite_eq_right h1).trans (ite_eq_right h2))
            rw [hz]
            simp [isSignedEntry]
    | succ r =>
      by_cases hlt : a < 2 * (r + 1) + 1
      · rw [cliffordGen_step_lt r a hlt, kron2p_apply_div]
        exact isSignedEntry_mul (ih a i.divNat j.divNat)
          (base_entries_signed i.modNat j.modNat).2.2.1
      · by_cases heq1 : a = 2 * (r + 1) + 1
        · subst heq1
          rw [cliffordGen_step_eq1 r, kron2p_apply_div]
          exact isSignedEntry_mul (isSignedEntry_one_apply i.divNat j.divNat)
            (base_entries_signed i.modNat j.modNat).2.1
        · by_cases heq2 : a = 2 * (r + 1) + 2
          · subst heq2
            rw [cliffordGen_step_eq2 r, kron2p_apply_div]
            exact isSignedEntry_mul (isSignedEntry_one_apply i.divNat j.divNat)
              (base_entries_signed i.modNat j.modNat).2.2.2
          · have hz : cliffordGen (r + 2) a = 0 := by
              rw [cliffordGen]
              exact (ite_eq_right hlt).trans ((ite_eq_right heq1).trans (ite_eq_right heq2))
            rw [hz]
            simp [isSignedEntry]

/-- **Universal Involutive Square Theorem (ALL `m ≥ 1`)**:
    `γ_a^2 = cliffordSign a • I_{2^m}` (exact split signature `(m+1, m)`). -/
theorem cliffordGen_sq (m : Nat) (hm : 1 ≤ m) (a : Nat) (ha : a < 2 * m + 1) :
    cliffordGen m a * cliffordGen m a =
      cliffordSign a • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) Int) := by
  induction m generalizing a with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases ha3 with rfl | rfl | rfl
      · change matX * matX = (1 : Int) • 1
        rw [matX_sq, one_smul]
      · change matZ * matZ = (1 : Int) • 1
        rw [matZ_sq, one_smul]
      · change matJ * matJ = (-1 : Int) • 1
        rw [matJ_sq]
        simp
    | succ r =>
      by_cases hlt : a < 2 * (r + 1) + 1
      · rw [cliffordGen_step_lt r a hlt, kron2p_mul, ih (by omega) a hlt, matZ_sq,
          kron2p_smul_left, kron2p_one]
      · by_cases heq1 : a = 2 * (r + 1) + 1
        · subst heq1
          rw [cliffordGen_step_eq1 r, kron2p_mul, one_mul, matX_sq, kron2p_one,
            cliffordSign_odd r, one_smul]
        · have heq2 : a = 2 * (r + 1) + 2 := by omega
          subst heq2
          rw [cliffordGen_step_eq2 r, kron2p_mul, one_mul, matJ_sq, kron2p_neg_right, kron2p_one,
            cliffordSign_even_ge2 r]
          simp

/-- **Universal Pairwise Anticommutation Theorem (ALL `m ≥ 1`)**:
    For all `a ≠ b < 2m + 1`, `γ_a γ_b + γ_b γ_a = 0`. -/
theorem cliffordGen_anticomm (m : Nat) (hm : 1 ≤ m) (a b : Nat)
    (ha : a < 2 * m + 1) (hb : b < 2 * m + 1) (hab : a ≠ b) :
    cliffordGen m a * cliffordGen m b + cliffordGen m b * cliffordGen m a = 0 := by
  induction m generalizing a b with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      have hb3 : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases ha3 with rfl | rfl | rfl <;> rcases hb3 with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact matXZ_anticomm
      · exact matXJ_anticomm
      · exact (add_comm (matZ * matX) (matX * matZ)).trans matXZ_anticomm
      · exact absurd rfl hab
      · exact matZJ_anticomm
      · exact (add_comm (matJ * matX) (matX * matJ)).trans matXJ_anticomm
      · exact (add_comm (matJ * matZ) (matZ * matJ)).trans matZJ_anticomm
      · exact absurd rfl hab
    | succ r =>
      by_cases ha_lt : a < 2 * (r + 1) + 1 <;> by_cases hb_lt : b < 2 * (r + 1) + 1
      · rw [cliffordGen_step_lt r a ha_lt, cliffordGen_step_lt r b hb_lt, kron2p_mul, kron2p_mul,
          ← kron2p_add_left, ih (by omega) a b ha_lt hb_lt hab, kron2p_zero_left]
      · by_cases hb1 : b = 2 * (r + 1) + 1
        · subst hb1
          rw [cliffordGen_step_lt r a ha_lt, cliffordGen_step_eq1 r, kron2p_mul, kron2p_mul,
            mul_one, one_mul, ← kron2p_add_right,
            add_comm (matZ * matX) (matX * matZ), matXZ_anticomm, kron2p_zero_right]
        · have hb2 : b = 2 * (r + 1) + 2 := by omega
          subst hb2
          rw [cliffordGen_step_lt r a ha_lt, cliffordGen_step_eq2 r, kron2p_mul, kron2p_mul,
            mul_one, one_mul, ← kron2p_add_right, matZJ_anticomm, kron2p_zero_right]
      · by_cases ha1 : a = 2 * (r + 1) + 1
        · subst ha1
          rw [cliffordGen_step_eq1 r, cliffordGen_step_lt r b hb_lt, kron2p_mul, kron2p_mul,
            mul_one, one_mul, ← kron2p_add_right, matXZ_anticomm, kron2p_zero_right]
        · have ha2 : a = 2 * (r + 1) + 2 := by omega
          subst ha2
          rw [cliffordGen_step_eq2 r, cliffordGen_step_lt r b hb_lt, kron2p_mul, kron2p_mul,
            mul_one, one_mul, ← kron2p_add_right,
            add_comm (matJ * matZ) (matZ * matJ), matZJ_anticomm, kron2p_zero_right]
      · have ha12 : a = 2 * (r + 1) + 1 ∨ a = 2 * (r + 1) + 2 := by omega
        have hb12 : b = 2 * (r + 1) + 1 ∨ b = 2 * (r + 1) + 2 := by omega
        rcases ha12 with rfl | rfl <;> rcases hb12 with rfl | rfl
        · exact absurd rfl hab
        · rw [cliffordGen_step_eq1 r, cliffordGen_step_eq2 r, kron2p_mul, kron2p_mul, one_mul,
            ← kron2p_add_right, matXJ_anticomm, kron2p_zero_right]
        · rw [cliffordGen_step_eq2 r, cliffordGen_step_eq1 r, kron2p_mul, kron2p_mul, one_mul,
            ← kron2p_add_right, add_comm (matJ * matX) (matX * matJ),
            matXJ_anticomm, kron2p_zero_right]
        · exact absurd rfl hab

/-- **Universal Transpose Symmetry Law (ALL `m ≥ 1`)**:
    `γ_a^T = cliffordSign a • γ_a` (`+1` symmetric for `a=0` or odd `a`,
    `-1` skew for even `a ≥ 2`). -/
theorem cliffordGen_trans (m : Nat) (hm : 1 ≤ m) (a : Nat) (ha : a < 2 * m + 1) :
    (cliffordGen m a)ᵀ = cliffordSign a • cliffordGen m a := by
  induction m generalizing a with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases ha3 with rfl | rfl | rfl
      · change matXᵀ = (1 : Int) • matX
        rw [matX_trans, one_smul]
      · change matZᵀ = (1 : Int) • matZ
        rw [matZ_trans, one_smul]
      · change matJᵀ = (-1 : Int) • matJ
        rw [matJ_trans, neg_one_smul]
    | succ r =>
      by_cases hlt : a < 2 * (r + 1) + 1
      · rw [cliffordGen_step_lt r a hlt, kron2p_trans, matZ_trans, ih (by omega) a hlt,
          kron2p_smul_left]
      · by_cases heq1 : a = 2 * (r + 1) + 1
        · subst heq1
          rw [cliffordGen_step_eq1 r, kron2p_trans, Matrix.transpose_one, matX_trans,
            cliffordSign_odd r, one_smul]
        · have heq2 : a = 2 * (r + 1) + 2 := by omega
          subst heq2
          rw [cliffordGen_step_eq2 r, kron2p_trans, Matrix.transpose_one, matJ_trans,
            kron2p_neg_right, cliffordSign_even_ge2 r, neg_one_smul]

/-- **Universal Orthogonality Theorem (ALL `m ≥ 1`)**:
    Every split real Clifford generator is an exact orthogonal signed-permutation matrix:
    `γ_a^T γ_a = I`. -/
theorem cliffordGen_orthog (m : Nat) (hm : 1 ≤ m) (a : Nat) (ha : a < 2 * m + 1) :
    (cliffordGen m a)ᵀ * cliffordGen m a = 1 := by
  rw [cliffordGen_trans m hm a ha, Matrix.smul_mul, cliffordGen_sq m hm a ha, smul_smul,
    cliffordSign_sq, one_smul]

/-! ### 3b. Row Permutations and Signed-Permutation Support -/

/-- Exact row-permutation target index of generator `γ_a` on row `i` (`0 ≤ i < 2^m`). -/
def cliffordPermCol : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | 1, a, i => if a = 1 then i else 1 - i
  | m + 2, a, i =>
      if a < 2 * (m + 1) + 1 then cliffordPermCol (m + 1) a (i / 2) * 2 + (i % 2)
      else (i / 2) * 2 + (1 - i % 2)

theorem cliffordPermCol_lt (m : Nat) (hm : 1 ≤ m) (a : Nat) (ha : a < 2 * m + 1)
    (i : Nat) (hi : i < 2 ^ m) : cliffordPermCol m a i < 2 ^ m := by
  induction m generalizing a i with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => unfold cliffordPermCol; split <;> omega
    | succ r =>
      have hi' : i / 2 < 2 ^ (r + 1) := by rw [Nat.pow_succ] at hi; omega
      rw [Nat.pow_succ]
      unfold cliffordPermCol
      split
      · have hlt := ih (by omega) a (by assumption) (i / 2) hi'
        omega
      · omega

private theorem matZ_bit_pm1 (p : Fin 2) : matZ p p = 1 ∨ matZ p p = -1 := by
  rw [matZ_entry, ite_eq_left rfl]
  by_cases h : p.val = 0 <;> simp [h]

private theorem matZ_bit_zero (p q : Fin 2) (hne : q.val ≠ p.val) : matZ p q = 0 := by
  have hne' : p ≠ q := by
    intro h
    exact hne (congrArg Fin.val h.symm)
  rw [matZ_entry]
  exact ite_eq_right hne'

private theorem matX_bit_one (p q : Fin 2) (h : q.val = 1 - p.val) : matX p q = 1 := by
  rw [matX_entry]
  exact ite_eq_left h

private theorem matX_bit_zero (p q : Fin 2) (hne : q.val ≠ 1 - p.val) : matX p q = 0 := by
  rw [matX_entry]
  exact ite_eq_right hne

private theorem matJ_bit_pm1 (p q : Fin 2) (h : q.val = 1 - p.val) :
    matJ p q = 1 ∨ matJ p q = -1 := by
  rw [matJ_entry, ite_eq_left h]
  by_cases h0 : p.val = 0 <;> simp [h0]

private theorem matJ_bit_zero (p q : Fin 2) (hne : q.val ≠ 1 - p.val) : matJ p q = 0 := by
  rw [matJ_entry]
  exact ite_eq_right hne

private theorem fin_val_eq_two_mul_divNat_add_modNat {N : Nat} (j : Fin (N * 2)) :
    j.val = 2 * j.divNat.val + j.modNat.val := by
  have h := Nat.div_add_mod j.val 2
  exact h.symm

private theorem fin_val_eq_mul_two_add {N : Nat} (j : Fin (N * 2)) (q r : Nat)
    (hr : r < 2) :
    j.val = q * 2 + r ↔ j.divNat.val = q ∧ j.modNat.val = r := by
  have hj := fin_val_eq_two_mul_divNat_add_modNat j
  have hd := j.divNat.isLt
  have hm := j.modNat.isLt
  constructor
  · intro h; constructor <;> omega
  · rintro ⟨h1, h2⟩; rw [h1, h2] at hj; omega

/-- **Universal Signed-Permutation Support Theorem (ALL `m ≥ 1`)**:
    In every row `i < 2^m` of `γ_a`, the entry at `j = cliffordPermCol m a i` is `±1`
    and every other entry `j ≠ cliffordPermCol m a i` is strictly `0`. -/
theorem cliffordGen_signed_perm_row (m : Nat) (hm : 1 ≤ m) (a : Nat) (ha : a < 2 * m + 1)
    (i j : Fin (2 ^ m)) :
    (j.val = cliffordPermCol m a i.val → (cliffordGen m a i j = 1 ∨ cliffordGen m a i j = -1)) ∧
    (j.val ≠ cliffordPermCol m a i.val → cliffordGen m a i j = 0) := by
  induction m generalizing a with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases ha3 with rfl | rfl | rfl <;>
        fin_cases i <;> fin_cases j <;>
        simp [cliffordGen, cliffordPermCol, matX, matZ, matJ]
    | succ r =>
      by_cases hlt : a < 2 * (r + 1) + 1
      · rw [cliffordGen_step_lt r a hlt, kron2p_apply_div]
        have hperm : cliffordPermCol (r + 2) a i.val =
            cliffordPermCol (r + 1) a i.divNat.val * 2 + i.modNat.val := by
          rw [cliffordPermCol]; simp [hlt]; rfl
        have hih := ih (by omega) a hlt i.divNat j.divNat
        have hri : i.modNat.val < 2 := i.modNat.isLt
        have hrj : j.modNat.val < 2 := j.modNat.isLt
        constructor
        · intro heq
          rw [hperm] at heq
          obtain ⟨hq, hr⟩ := (fin_val_eq_mul_two_add j
            (cliffordPermCol (r + 1) a i.divNat.val) i.modNat.val hri).mp heq
          have hrf : j.modNat = i.modNat := Fin.ext hr
          rw [hrf]
          rcases hih.1 hq with hA | hA <;>
            rcases matZ_bit_pm1 i.modNat with hB | hB <;> simp [hA, hB]
        · intro hne
          rw [hperm] at hne
          by_cases hq : j.divNat.val = cliffordPermCol (r + 1) a i.divNat.val
          · have hmod : j.modNat.val ≠ i.modNat.val := by
              intro h
              apply hne
              have hj := fin_val_eq_two_mul_divNat_add_modNat j
              rw [hq] at hj
              omega
            have hz := matZ_bit_zero i.modNat j.modNat hmod
            rw [hz, Int.mul_zero]
          · rw [hih.2 hq, Int.zero_mul]
      · have hperm : cliffordPermCol (r + 2) a i.val =
            i.divNat.val * 2 + (1 - i.modNat.val) := by
          rw [cliffordPermCol]; simp [hlt]; rfl
        by_cases heq1 : a = 2 * (r + 1) + 1
        · subst heq1
          rw [cliffordGen_step_eq1 r, kron2p_apply_div]
          have hri : i.modNat.val < 2 := i.modNat.isLt
          constructor
          · intro heq
            rw [hperm] at heq
            obtain ⟨hq, hr⟩ := (fin_val_eq_mul_two_add j i.divNat.val
              (1 - i.modNat.val) (by omega)).mp heq
            have hdf : i.divNat = j.divNat := (Fin.ext hq).symm
            have h1 : (1 : Matrix (Fin (2 ^ (r + 1))) (Fin (2 ^ (r + 1))) Int)
                i.divNat j.divNat = 1 := by
              rw [Matrix.one_apply]
              exact ite_eq_left hdf
            rw [h1, one_mul, matX_bit_one i.modNat j.modNat hr]
            exact Or.inl rfl
          · intro hne
            rw [hperm] at hne
            by_cases hq : j.divNat.val = i.divNat.val
            · have hmod : j.modNat.val ≠ 1 - i.modNat.val := by
                intro h
                apply hne
                have hj := fin_val_eq_two_mul_divNat_add_modNat j
                rw [hq] at hj
                omega
              have hz := matX_bit_zero i.modNat j.modNat hmod
              rw [hz, Int.mul_zero]
            · have hnef : i.divNat ≠ j.divNat := fun h => hq (congrArg Fin.val h.symm)
              have hz : (1 : Matrix (Fin (2 ^ (r + 1))) (Fin (2 ^ (r + 1))) Int)
                  i.divNat j.divNat = 0 := by
                rw [Matrix.one_apply]
                exact ite_eq_right hnef
              rw [hz, zero_mul]
        · have heq2 : a = 2 * (r + 1) + 2 := by omega
          subst heq2
          rw [cliffordGen_step_eq2 r, kron2p_apply_div]
          have hri : i.modNat.val < 2 := i.modNat.isLt
          constructor
          · intro heq
            rw [hperm] at heq
            obtain ⟨hq, hr⟩ := (fin_val_eq_mul_two_add j i.divNat.val
              (1 - i.modNat.val) (by omega)).mp heq
            have hdf : i.divNat = j.divNat := (Fin.ext hq).symm
            have h1 : (1 : Matrix (Fin (2 ^ (r + 1))) (Fin (2 ^ (r + 1))) Int)
                i.divNat j.divNat = 1 := by
              rw [Matrix.one_apply]
              exact ite_eq_left hdf
            rw [h1, one_mul]
            exact matJ_bit_pm1 i.modNat j.modNat hr
          · intro hne
            rw [hperm] at hne
            by_cases hq : j.divNat.val = i.divNat.val
            · have hmod : j.modNat.val ≠ 1 - i.modNat.val := by
                intro h
                apply hne
                have hj := fin_val_eq_two_mul_divNat_add_modNat j
                rw [hq] at hj
                omega
              have hz := matJ_bit_zero i.modNat j.modNat hmod
              rw [hz, Int.mul_zero]
            · have hnef : i.divNat ≠ j.divNat := fun h => hq (congrArg Fin.val h.symm)
              have hz : (1 : Matrix (Fin (2 ^ (r + 1))) (Fin (2 ^ (r + 1))) Int)
                  i.divNat j.divNat = 0 := by
                rw [Matrix.one_apply]
                exact ite_eq_right hnef
              rw [hz, zero_mul]

/-! ### 4. Universal Pauli-Clifford Fierz Completeness Theorem (ALL `m ≥ 0`) -/

/-- `4` real Pauli basis matrices on `2 × 2`: `0 ↦ I, 1 ↦ X, 2 ↦ Z, 3 ↦ J`. -/
def pauli2 (p : Nat) : Matrix (Fin 2) (Fin 2) Int :=
  if p = 0 then 1
  else if p = 1 then matX
  else if p = 2 then matZ
  else matJ

/-- Exact inverses of the `4` real Pauli matrices (`J^{-1} = -J`, others self-inverse). -/
def pauli2Inv (p : Nat) : Matrix (Fin 2) (Fin 2) Int :=
  if p = 3 then (-1 : Int) • matJ else pauli2 p

@[simp] theorem pauli2_zero : pauli2 0 = 1 := by simp [pauli2]

@[simp] theorem pauli2_one : pauli2 1 = matX := by simp [pauli2]

@[simp] theorem pauli2_two : pauli2 2 = matZ := by simp [pauli2]

@[simp] theorem pauli2_three : pauli2 3 = matJ := by simp [pauli2]

@[simp] theorem pauli2Inv_zero : pauli2Inv 0 = 1 := by simp [pauli2Inv, pauli2]

@[simp] theorem pauli2Inv_one : pauli2Inv 1 = matX := by simp [pauli2Inv, pauli2]

@[simp] theorem pauli2Inv_two : pauli2Inv 2 = matZ := by simp [pauli2Inv, pauli2]

@[simp] theorem pauli2Inv_three : pauli2Inv 3 = (-1 : Int) • matJ := by
  simp [pauli2Inv]

theorem pauli2_fierz_completeness (x y u v : Fin 2) :
    (∑ p ∈ Finset.range 4, pauli2 p x u * pauli2Inv p y v) =
      2 * swapTensor x.val y.val u.val v.val := by
  fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;> decide

/-- `m`-fold Kronecker product of `{I, X, Z, J}` indexed by `idx ∈ {0, ..., 4^m - 1}`. -/
def pauliTensor : (m : Nat) → Nat → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) Int
  | 0, _ => 1
  | m + 1, idx => kron2p m (pauliTensor m (idx / 4)) (pauli2 (idx % 4))

/-- Exact inverse `m`-fold Kronecker product `P_idx^{-1}`. -/
def pauliTensorInv : (m : Nat) → Nat → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) Int
  | 0, _ => 1
  | m + 1, idx => kron2p m (pauliTensorInv m (idx / 4)) (pauli2Inv (idx % 4))

/-- The second factor used by the tensor contraction is a two-sided inverse. -/
theorem pauliTensor_inverse (m p : Nat) :
    pauliTensor m p * pauliTensorInv m p = 1 ∧ pauliTensorInv m p * pauliTensor m p = 1 := by
  induction m generalizing p with
  | zero => simp [pauliTensor, pauliTensorInv]
  | succ k ih =>
    have base (j : Fin 4) :
        pauli2 j * pauli2Inv j = 1 ∧ pauli2Inv j * pauli2 j = 1 := by
      fin_cases j <;> constructor <;> ext i l <;> fin_cases i <;> fin_cases l <;> decide
    have h := base ⟨p % 4, Nat.mod_lt _ (by decide)⟩
    rw [pauliTensor, pauliTensorInv, kron2p_mul, kron2p_mul, (ih _).1, (ih _).2,
      h.1, h.2, kron2p_one]
    exact ⟨rfl, rfl⟩

/-- Exact Fierz sum `∑_{idx=0}^{4^m - 1} P_idx(x, u) * P_idx^{-1}(y, v)`. -/
def pauliFierzSum (m : Nat) (x y u v : Fin (2 ^ m)) : Int :=
  ∑ idx ∈ Finset.range (4 ^ m), pauliTensor m idx x u * pauliTensorInv m idx y v

/-- The `4^m` real Pauli tensors reconstruct `2^m · SWAP` in every dimension `2^m`. -/
theorem pauli_fierz_completeness_all_m (m : Nat) (x y u v : Fin (2 ^ m)) :
    pauliFierzSum m x y u v =
      ((2 ^ m : Nat) : Int) * swapTensor x.val y.val u.val v.val := by
  induction m with
  | zero =>
    fin_cases x; fin_cases y; fin_cases u; fin_cases v
    simp [pauliFierzSum, pauliTensor, pauliTensorInv, swapTensor]
  | succ k ih =>
    unfold pauliFierzSum
    rw [Nat.pow_succ 4, sum_range_blocks]
    have hterm : ∀ q ∈ Finset.range (4 ^ k),
        (∑ p ∈ Finset.range 4, pauliTensor (k + 1) (q * 4 + p) x u *
          pauliTensorInv (k + 1) (q * 4 + p) y v) =
        (pauliTensor k q x.divNat u.divNat * pauliTensorInv k q y.divNat v.divNat) *
          (∑ p ∈ Finset.range 4,
            pauli2 p x.modNat u.modNat * pauli2Inv p y.modNat v.modNat) := by
      intro q _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_range] at hp
      rw [pauliTensor, pauliTensorInv, kron2p_apply_div, kron2p_apply_div,
        show (q * 4 + p) / 4 = q by omega, show (q * 4 + p) % 4 = p by omega]
      exact mul_mul_mul_comm _ _ _ _
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    change pauliFierzSum k x.divNat y.divNat u.divNat v.divNat *
        (∑ p ∈ Finset.range 4,
          pauli2 p x.modNat u.modNat * pauli2Inv p y.modNat v.modNat) = _
    rw [ih x.divNat y.divNat u.divNat v.divNat,
      pauli2_fierz_completeness x.modNat y.modNat u.modNat v.modNat]
    have hsw : swapTensor x.divNat.val y.divNat.val u.divNat.val v.divNat.val *
        swapTensor x.modNat.val y.modNat.val u.modNat.val v.modNat.val =
        swapTensor x.val y.val u.val v.val := by
      unfold swapTensor
      have hx := fin_val_eq_two_mul_divNat_add_modNat x
      have hy := fin_val_eq_two_mul_divNat_add_modNat y
      have hu := fin_val_eq_two_mul_divNat_add_modNat u
      have hv := fin_val_eq_two_mul_divNat_add_modNat v
      by_cases h : x.val = v.val ∧ y.val = u.val
      · rcases h with ⟨hxv, hyu⟩
        have hxm := x.modNat.isLt
        have hvm := v.modNat.isLt
        have hym := y.modNat.isLt
        have hum := u.modNat.isLt
        have hmd : x.modNat = v.modNat := Fin.ext (by omega)
        have had : x.divNat = v.divNat := Fin.ext (by omega)
        have hmu : y.modNat = u.modNat := Fin.ext (by omega)
        have hdu : y.divNat = u.divNat := Fin.ext (by omega)
        rw [hmd, had, hmu, hdu, hxv, hyu]
        simp
      · have hne : ¬ (x.divNat.val = v.divNat.val ∧ y.divNat.val = u.divNat.val ∧
            x.modNat.val = v.modNat.val ∧ y.modNat.val = u.modNat.val) := by
          intro ⟨h1, h2, h3, h4⟩
          apply h
          constructor <;> omega
        by_cases hd : x.divNat.val = v.divNat.val ∧ y.divNat.val = u.divNat.val
        · have hm : ¬ (x.modNat.val = v.modNat.val ∧ y.modNat.val = u.modNat.val) := by
            intro hm'; exact hne ⟨hd.1, hd.2, hm'.1, hm'.2⟩
          simp [h, hd, hm]
        · simp [h, hd]
    have hpow : ((2 ^ (k + 1) : Nat) : Int) = ((2 ^ k : Nat) : Int) * 2 := by
      rw [Nat.pow_succ, Int.natCast_mul]; rfl
    rw [hpow, ← hsw]
    ring

/-! ### 5. Exact Symbolic Pauli-Group Algebra & Clifford Blade Bijection (`m = 1, 2, 3`) -/

/-- Exact projective multiplication of two `2 × 2` Pauli indices `{0:I, 1:X, 2:Z, 3:J}`:
    returns `(sign, index)` such that `pauli2 a * pauli2 b = sign • pauli2 idx`. -/
def pauli2MulSpec (a b : Nat) : Int × Nat :=
  match a, b with
  | 0, q => (1, q)
  | p, 0 => (1, p)
  | 1, 1 => (1, 0)
  | 1, 2 => (1, 3)
  | 1, 3 => (1, 2)
  | 2, 1 => (-1, 3)
  | 2, 2 => (1, 0)
  | 2, 3 => (-1, 1)
  | 3, 1 => (-1, 2)
  | 3, 2 => (1, 1)
  | 3, 3 => (-1, 0)
  | _, _ => (0, 0)

theorem pauli2_mul_spec_correct (a b : Nat) (ha : a < 4) (hb : b < 4) :
    pauli2 a * pauli2 b = (pauli2MulSpec a b).1 • pauli2 (pauli2MulSpec a b).2 := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl | rfl
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- Exact Pauli tensor product multiplication spec on `m` qubits:
    `pauliTensor m a * pauliTensor m b = sign • pauliTensor m idx`. -/
def pauliTensorMulSpec : Nat → Nat → Nat → Int × Nat
  | 0, _, _ => (1, 0)
  | m + 1, a, b =>
      let (s1, q1) := pauliTensorMulSpec m (a / 4) (b / 4)
      let (s2, q2) := pauli2MulSpec (a % 4) (b % 4)
      (s1 * s2, q1 * 4 + q2)

theorem pauliTensorMulSpec_lt (m a b : Nat) :
    (pauliTensorMulSpec m a b).2 < 4 ^ m := by
  induction m generalizing a b with
  | zero => simp [pauliTensorMulSpec]
  | succ k ih =>
    simp only [pauliTensorMulSpec]
    have h1 := ih (a / 4) (b / 4)
    have h2 : (pauli2MulSpec (a % 4) (b % 4)).2 < 4 := by
      have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
      have hb4 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases ha4 with h | h | h | h <;> rcases hb4 with g | g | g | g <;>
        simp [h, g, pauli2MulSpec]
    rw [Nat.pow_succ]
    omega

theorem pauliTensor_mul_spec_correct (m a b : Nat) (ha : a < 4 ^ m) (hb : b < 4 ^ m) :
    pauliTensor m a * pauliTensor m b =
      (pauliTensorMulSpec m a b).1 • pauliTensor m (pauliTensorMulSpec m a b).2 := by
  induction m generalizing a b with
  | zero =>
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    simp [pauliTensor, pauliTensorMulSpec]
  | succ k ih =>
    have ha' : a / 4 < 4 ^ k := by rw [Nat.pow_succ] at ha; omega
    have hb' : b / 4 < 4 ^ k := by rw [Nat.pow_succ] at hb; omega
    have h2lt : (pauli2MulSpec (a % 4) (b % 4)).2 < 4 := by
      have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
      have hb4 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases ha4 with h | h | h | h <;> rcases hb4 with g | g | g | g <;>
        simp [h, g, pauli2MulSpec]
    have hq : ((pauliTensorMulSpec k (a / 4) (b / 4)).2 * 4 +
        (pauli2MulSpec (a % 4) (b % 4)).2) / 4 =
        (pauliTensorMulSpec k (a / 4) (b / 4)).2 := by omega
    have hr : ((pauliTensorMulSpec k (a / 4) (b / 4)).2 * 4 +
        (pauli2MulSpec (a % 4) (b % 4)).2) % 4 =
        (pauli2MulSpec (a % 4) (b % 4)).2 := by omega
    simp only [pauliTensor, pauliTensorMulSpec]
    rw [kron2p_mul, ih (a / 4) (b / 4) ha' hb',
      pauli2_mul_spec_correct (a % 4) (b % 4) (Nat.mod_lt a (by omega))
        (Nat.mod_lt b (by omega))]
    rw [hq, hr]
    rw [kron2p_smul_left, kron2p_smul_right, smul_smul]

/-- Exact Pauli tensor index of each generator `cliffordGen m a`. -/
def cliffordGenPauliIdx : Nat → Nat → Nat
  | 0, _ => 0
  | 1, a => if a = 0 then 1 else if a = 1 then 2 else 3
  | m + 2, a =>
      if a < 2 * (m + 1) + 1 then cliffordGenPauliIdx (m + 1) a * 4 + 2
      else if a = 2 * (m + 1) + 1 then 1
      else 3

private theorem cliffordGenPauliIdx_step_lt (r a : Nat) (h : a < 2 * (r + 1) + 1) :
    cliffordGenPauliIdx (r + 2) a = cliffordGenPauliIdx (r + 1) a * 4 + 2 := by
  rw [cliffordGenPauliIdx]; simp [h]

private theorem cliffordGenPauliIdx_step_eq1 (r : Nat) :
    cliffordGenPauliIdx (r + 2) (2 * (r + 1) + 1) = 1 := by
  rw [cliffordGenPauliIdx]
  simp

private theorem cliffordGenPauliIdx_step_eq2 (r : Nat) :
    cliffordGenPauliIdx (r + 2) (2 * (r + 1) + 2) = 3 := by
  rw [cliffordGenPauliIdx]
  simp

theorem cliffordGenPauliIdx_lt (m : Nat) (hm : 1 ≤ m) (a : Nat) (ha : a < 2 * m + 1) :
    cliffordGenPauliIdx m a < 4 ^ m := by
  induction m generalizing a with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      unfold cliffordGenPauliIdx
      split
      · omega
      · split <;> omega
    | succ r =>
      rw [Nat.pow_succ]
      unfold cliffordGenPauliIdx
      split
      · have h := ih (by omega) a (by assumption)
        omega
      · have hp : 1 ≤ 4 ^ (r + 1) := Nat.one_le_pow (r + 1) 4 (by omega)
        split <;> omega

theorem pauliTensor_zero_eq_id (m : Nat) :
    pauliTensor m 0 = (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) Int) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [pauliTensor, Nat.zero_div, Nat.zero_mod, pauli2_zero]
    rw [ih, kron2p_one]

/-- Exact identification `cliffordGen m a = pauliTensor m (cliffordGenPauliIdx m a)`
    for ALL `m ≥ 1`. -/
theorem cliffordGen_eq_pauliTensor (m : Nat) (hm : 1 ≤ m) (a : Nat) (ha : a < 2 * m + 1) :
    cliffordGen m a = pauliTensor m (cliffordGenPauliIdx m a) := by
  induction m generalizing a with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases ha3 with rfl | rfl | rfl <;>
        (ext i j; fin_cases i <;> fin_cases j <;> decide)
    | succ r =>
      by_cases hlt : a < 2 * (r + 1) + 1
      · rw [cliffordGen_step_lt r a hlt, cliffordGenPauliIdx_step_lt r a hlt]
        have hq : (cliffordGenPauliIdx (r + 1) a * 4 + 2) / 4 =
            cliffordGenPauliIdx (r + 1) a := by omega
        have hr : (cliffordGenPauliIdx (r + 1) a * 4 + 2) % 4 = 2 := by omega
        rw [pauliTensor, hq, hr, pauli2_two]
        rw [← ih (by omega) a hlt]
      · by_cases heq1 : a = 2 * (r + 1) + 1
        · subst heq1
          rw [cliffordGen_step_eq1 r, cliffordGenPauliIdx_step_eq1 r, pauliTensor]
          rw [show (1 : Nat) / 4 = 0 from rfl, show (1 : Nat) % 4 = 1 from rfl,
            pauliTensor_zero_eq_id, pauli2_one]
        · have heq2 : a = 2 * (r + 1) + 2 := by omega
          subst heq2
          rw [cliffordGen_step_eq2 r, cliffordGenPauliIdx_step_eq2 r, pauliTensor]
          rw [show (3 : Nat) / 4 = 0 from rfl, show (3 : Nat) % 4 = 3 from rfl,
            pauliTensor_zero_eq_id, pauli2_three]

/-- Recursive helper multiplying Clifford generators selected by the lower `a` bits of `mask`. -/
def bladeSpecAux (m mask : Nat) : Nat → Int × Nat → Int × Nat
  | 0, acc => acc
  | a + 1, acc =>
      let acc' := bladeSpecAux m mask a acc
      if (mask >>> a) % 2 = 1 then
        let (ms, mp) := pauliTensorMulSpec m acc'.2 (cliffordGenPauliIdx m a)
        (acc'.1 * ms, mp)
      else acc'

/-- Exact Pauli-product evaluation of a Clifford blade `Γ_S` for bitmask `mask < 2^(2m+1)`:
    returns `(sign, pauliIdx)` with `sign ∈ {-1, +1}` and `pauliIdx < 4^m`. -/
def bladeSpec (m : Nat) (mask : Nat) : Int × Nat :=
  bladeSpecAux m mask (2 * m + 1) (1, 0)

/-- Hamming weight (grade `|S|`) of a bitmask on `n` bits. -/
def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, mask => popcount n mask + (mask >>> n) % 2

/-- All bitmasks of grade `≤ m` on `2m + 1` bits. -/
def lowGradeMasks (m : Nat) : List Nat :=
  (List.range (2 ^ (2 * m + 1))).filter (fun mask => popcount (2 * m + 1) mask ≤ m)

/-! ### 6. Concrete specializations for three, five and seven generators -/

/-- Exact intertwiner `C` for `m = 1` (`Cl_3`): `C = γ_2 = J`, `C^2 = -I_2`,
    `C γ_a C^{-1} = -γ_a^T`. -/
def intertwinerC1 : Matrix (Fin 2) (Fin 2) Int := matJ

/-- Exact intertwiner `C` for `m = 2`: `C = γ_2 γ_4 = J ⊗ (-X)`,
    `C^2 = -I_4`, `C^T = -C`. -/
def intertwinerC2 : Matrix (Fin 4) (Fin 4) Int :=
  kron2 matJ ((-1 : Int) • matX)

/-- Exact intertwiner `C` for `m = 3`: `C = γ_2 γ_4 γ_6 = J ⊗ (-X) ⊗ J`,
    `C^2 = +I_8`. -/
def intertwinerC3 : Matrix (Fin 8) (Fin 8) Int :=
  kron2 intertwinerC2 matJ

/-- **Concrete `Cl_3` (`m = 1`) Generators Theorem**:
    exact anticommutation and split `(2, 1)` squares. -/
theorem cl3_generators_anticomm_and_sq :
    (∀ a, a < 3 →
      cliffordGen 1 a * cliffordGen 1 a = cliffordSign a • 1) ∧
    (∀ a b, a < 3 → b < 3 → a ≠ b →
      cliffordGen 1 a * cliffordGen 1 b + cliffordGen 1 b * cliffordGen 1 a = 0) :=
  ⟨fun a ha => cliffordGen_sq 1 (by omega) a ha,
   fun a b ha hb hab => cliffordGen_anticomm 1 (by omega) a b ha hb hab⟩

/-- **Concrete `Cl_3` (`m = 1`) Intertwiner Theorem**:
    `C_1^2 = -I_2` and `C_1 γ_a (-C_1) = -γ_a^T`. -/
theorem cl3_intertwiner_C (a : Nat) (ha : a < 3) :
    intertwinerC1 * intertwinerC1 = (-1 : Int) • 1 ∧
    intertwinerC1 * cliffordGen 1 a * ((-1 : Int) • intertwinerC1) =
      (-1 : Int) • (cliffordGen 1 a)ᵀ := by
  have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases ha3 with rfl | rfl | rfl <;>
    refine ⟨?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- **Five generators (`m = 2`)**:
    exact anticommutation and split `(3, 2)` squares. -/
theorem cl5_generators_anticomm_and_sq :
    (∀ a, a < 5 →
      cliffordGen 2 a * cliffordGen 2 a = cliffordSign a • 1) ∧
    (∀ a b, a < 5 → b < 5 → a ≠ b →
      cliffordGen 2 a * cliffordGen 2 b + cliffordGen 2 b * cliffordGen 2 a = 0) :=
  ⟨fun a ha => cliffordGen_sq 2 (by omega) a ha,
   fun a b ha hb hab => cliffordGen_anticomm 2 (by omega) a b ha hb hab⟩

/-- **Symplectic intertwiner (`m = 2`)**:
    `C_2^2 = -I_4`, `C_2^T = -C_2`, and `C_2 γ_a (-C_2) = +γ_a^T` for all 5 generators. -/
theorem cl5_intertwiner_C (a : Nat) (ha : a < 5) :
    intertwinerC2 * intertwinerC2 = (-1 : Int) • 1 ∧
    intertwinerC2ᵀ = (-1 : Int) • intertwinerC2 ∧
    intertwinerC2 * cliffordGen 2 a * ((-1 : Int) • intertwinerC2) =
      (cliffordGen 2 a)ᵀ := by
  have ha5 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases ha5 with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- **Seven generators (`m = 3`)**:
    exact anticommutation and split `(4, 3)` squares. -/
theorem cl7_generators_anticomm_and_sq :
    (∀ a, a < 7 →
      cliffordGen 3 a * cliffordGen 3 a = cliffordSign a • 1) ∧
    (∀ a b, a < 7 → b < 7 → a ≠ b →
      cliffordGen 3 a * cliffordGen 3 b + cliffordGen 3 b * cliffordGen 3 a = 0) :=
  ⟨fun a ha => cliffordGen_sq 3 (by omega) a ha,
   fun a b ha hb hab => cliffordGen_anticomm 3 (by omega) a b ha hb hab⟩

/-- **Concrete `Cl_7` (`m = 3`) Intertwiner Square & Symmetry Theorem**:
    `C_3^2 = +I_8` and `C_3^T = +C_3`. -/
theorem cl7_intertwiner_C3_sq_and_symm :
    intertwinerC3 * intertwinerC3 = 1 ∧ intertwinerC3ᵀ = intertwinerC3 := by
  have hc := cl5_intertwiner_C 0 (by omega)
  have hneg : (-1 : Matrix (Fin 2) (Fin 2) Int) = (-1 : Int) • 1 := by simp
  constructor
  · rw [show intertwinerC3 = kron2 intertwinerC2 matJ from rfl, kron2_mul, hc.1, matJ_sq,
      hneg, kron2_smul_left, kron2_smul_right, kron2_one, smul_smul]
    simp
  · rw [show intertwinerC3 = kron2 intertwinerC2 matJ from rfl, kron2_trans, hc.2.1,
      matJ_trans]
    have hneg2 : (-matJ : Matrix (Fin 2) (Fin 2) Int) = (-1 : Int) • matJ := by simp
    rw [hneg2, kron2_smul_left, kron2_smul_right, smul_smul]
    simp

/-- **Exact Pseudoscalar Identity (`Cl_3`, `Cl_5`, `Cl_7`)**:
    The product of all `2m + 1` generators equals `-I_{2^m}`
    (matching `bladeSpec m (2^(2m+1) - 1) = (-1, 0)`). -/
theorem clifford_pseudoscalar_eq_neg_id_m123 :
    bladeSpec 1 7 = (-1, 0) ∧ bladeSpec 2 31 = (-1, 0) ∧ bladeSpec 3 127 = (-1, 0) := by
  decide

/-- **Exact Blade-to-Pauli Bijection Theorem (`Cl_3`, `Cl_5`, `Cl_7`)**:
    For `m = 1, 2, 3`, the `4^m` Clifford blades of grade `≤ m` map bijectively (with signs `±1`)
    onto the `4^m` Pauli tensor products `{0, ..., 4^m - 1}`! -/
theorem clifford_blades_biject_pauli_m123 :
    ((lowGradeMasks 1).length = 4 ∧
      (List.range 4).all (fun p =>
        (lowGradeMasks 1).countP (fun m => (bladeSpec 1 m).2 == p) == 1) ∧
      (lowGradeMasks 1).all (fun m => (bladeSpec 1 m).1 == 1 || (bladeSpec 1 m).1 == -1)) ∧
    ((lowGradeMasks 2).length = 16 ∧
      (List.range 16).all (fun p =>
        (lowGradeMasks 2).countP (fun m => (bladeSpec 2 m).2 == p) == 1) ∧
      (lowGradeMasks 2).all (fun m => (bladeSpec 2 m).1 == 1 || (bladeSpec 2 m).1 == -1)) ∧
    ((lowGradeMasks 3).length = 64 ∧
      (List.range 64).all (fun p =>
        (lowGradeMasks 3).countP (fun m => (bladeSpec 3 m).2 == p) == 1) ∧
      (lowGradeMasks 3).all (fun m => (bladeSpec 3 m).1 == 1 || (bladeSpec 3 m).1 == -1)) := by
  decide

/-- The four Pauli matrices for `m = 1` reconstruct `2 · SWAP_2`. -/
theorem cl3_fierz_completeness (x y u v : Fin 2) :
    pauliFierzSum 1 x y u v = 2 * swapTensor x.val y.val u.val v.val :=
  pauli_fierz_completeness_all_m 1 x y u v

/-- The sixteen Pauli tensors for `m = 2` reconstruct `4 · SWAP_4`. -/
theorem cl5_fierz_completeness (x y u v : Fin 4) :
    pauliFierzSum 2 x y u v = 4 * swapTensor x.val y.val u.val v.val :=
  pauli_fierz_completeness_all_m 2 x y u v

/-- The sixty-four Pauli tensors for `m = 3` reconstruct `8 · SWAP_8`. -/
theorem cl7_fierz_completeness (x y u v : Fin 8) :
    pauliFierzSum 3 x y u v = 8 * swapTensor x.val y.val u.val v.val :=
  pauli_fierz_completeness_all_m 3 x y u v

/-- **Exact Split Signature Counts (`Cl_3`, `Cl_5`, `Cl_7`)**:
    `m + 1` positive-square generators and `m` negative-square generators. -/
theorem clifford_signature_counts_m123 :
    ((List.range 3).countP (fun a => cliffordSign a == 1) = 2 ∧
     (List.range 3).countP (fun a => cliffordSign a == -1) = 1) ∧
    ((List.range 5).countP (fun a => cliffordSign a == 1) = 3 ∧
     (List.range 5).countP (fun a => cliffordSign a == -1) = 2) ∧
    ((List.range 7).countP (fun a => cliffordSign a == 1) = 4 ∧
     (List.range 7).countP (fun a => cliffordSign a == -1) = 3) := by
  decide

end Papers.real_clifford_fierz_crossing.CliffordGenerators
