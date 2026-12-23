/-
Copyright (c) 2026 Haris Mekic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haris Mekic
-/
module

/-!
# Papers.real_clifford_fierz_crossing.CliffordGenerators

Module 1: Split Real Clifford Algebras `Cl_{m+1,m}(R)` and Pauli-Clifford Fierz Completeness.

Formalizes the exact split real Clifford algebra `Cl_{m+1,m}(R) ≅ M_{2^m}(R)`:
  1. Exact integer matrix algebra and Kronecker product `kron2` with universal mixed-product law
     `(A ⊗ C)(B ⊗ D) = (AB) ⊗ (CD)`.
  2. Exact `2 × 2` signed-permutation Pauli basis `{I, X, Z, J}` in `{-1, 0, +1}`.
  3. Universal recursive construction `cliffordGen m a` (`0 ≤ a < 2m+1`) matching the
     recursive split-signature construction
     with explicit integer matrices, with **UNIVERSAL proofs for ALL `m ≥ 1`**:
       - Entries strictly in `{-1, 0, +1}` (`cliffordGen_entry_in_pm1_zero`),
       - Involutive squares `γ_a^2 = cliffordSign a • I` of split signature `(m+1, m)`
         (`cliffordGen_sq`),
       - Exact pairwise anticommutation `γ_a γ_b + γ_b γ_a = 0` for `a ≠ b`
         (`cliffordGen_anticomm`),
       - Exact transpose law `γ_a^T = cliffordSign a • γ_a` (`cliffordGen_trans`),
       - Exact orthogonality `γ_a^T γ_a = I` (`cliffordGen_orthog`),
       - Exact signed-permutation row uniqueness (`cliffordGen_signed_perm_row`),
       - Universal Pauli-Clifford Fierz completeness `∑_{P} P_{x,u} (P^{-1})_{y,v} = 2^m SWAP_{2^m}`
         for ALL `m ≥ 0` (`pauli_fierz_completeness_all_m`).
  4. Concrete specializations for `m = 1` (`Cl_3`), `m = 2` (`Cl_5 ≅ Sp(4)`),
     and `m = 3` (`Cl_7 ≅ Spin(7)`), including exact signed-permutation
     intertwiners `C` (`C γ_a C^{-1} = ±γ_a^T`), exact pseudoscalar identities
     `γ_0 ⋯ γ_{2m} = -I_{2^m}`, and exact grade-sum Clifford Fierz completeness
     reconstructing `2^m · SWAP_{2^m}`!
-/

@[expose] public section

namespace Papers.real_clifford_fierz_crossing.CliffordGenerators

/-! ### 1. Exact Finite Integer Sums & Matrix Algebra -/

/-- Exact finite integer sum `∑_{k = 0}^{n - 1} f k`. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

theorem sumInt_zero (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumInt, ih]

theorem sumInt_congr (n : Nat) (f g : Nat → Int) (h : ∀ k, k < n → f k = g k) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun k => f k + g k) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumInt n (fun k => f k * c) = sumInt n f * c := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, ih, Int.add_mul]

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun k => c * f k) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, ih, Int.mul_add]

theorem sumInt_double (n : Nat) (f : Nat → Int) :
    sumInt (n * 2) f = sumInt n (fun k => f (k * 2) + f (k * 2 + 1)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : (k + 1) * 2 = k * 2 + 2 := by omega
    rw [h1]
    simp only [sumInt, ih]
    omega

theorem sumInt_quad (n : Nat) (f : Nat → Int) :
    sumInt (n * 4) f =
      sumInt n (fun k => f (k * 4) + f (k * 4 + 1) + f (k * 4 + 2) + f (k * 4 + 3)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : (k + 1) * 4 = k * 4 + 4 := by omega
    rw [h1]
    simp only [sumInt, ih]
    omega

theorem sumInt_delta (n a : Nat) (ha : a < n) (v : Int) :
    sumInt n (fun k => if k = a then v else 0) = v := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumInt]
    by_cases hma : m = a
    · subst hma
      have h0 : sumInt m (fun k => if k = m then v else 0) = 0 := by
        rw [sumInt_congr m _ (fun _ => 0) (fun k hk => by simp [Nat.ne_of_lt hk])]
        exact sumInt_zero m
      simp [h0]
    · have ha' : a < m := by omega
      simp [hma, ih ha']

private theorem int_neg1_mul_neg1 (x y : Int) : ((-1 : Int) * x) * ((-1 : Int) * y) = x * y := by
  rw [Int.neg_one_mul, Int.neg_one_mul, Int.neg_mul_neg]

private theorem int_neg1_mul_neg1_triple (x y : Int) :
    ((-1 : Int) * x) * ((-1 : Int) * ((-1 : Int) * y)) = (-1 : Int) * (x * y) := by
  rw [Int.neg_one_mul, Int.neg_one_mul, Int.neg_one_mul, Int.neg_neg, Int.neg_mul, Int.neg_one_mul]

/-- Integer matrix represented functionally on `Nat × Nat → Int`. -/
abbrev Mat := Nat → Nat → Int

/-- Identity matrix `I_{i,j} = δ_{i,j}`. -/
def matId (i j : Nat) : Int := if i = j then 1 else 0

/-- Zero matrix. -/
def matZero (_ _ : Nat) : Int := 0

/-- Matrix addition. -/
def matAdd (A B : Mat) (i j : Nat) : Int := A i j + B i j

/-- Scalar multiplication. -/
def matScale (c : Int) (A : Mat) (i j : Nat) : Int := c * A i j

/-- Matrix transpose. -/
def matTrans (A : Mat) (i j : Nat) : Int := A j i

/-- Matrix multiplication of `N × N` matrices. -/
def matMul (N : Nat) (A B : Mat) (i j : Nat) : Int :=
  sumInt N (fun k => A i k * B k j)

/-- Kronecker product `A ⊗ B` where `B` is a `2 × 2` matrix:
    `(A ⊗ B)_{2i+p, 2j+q} = A_{i,j} B_{p,q}`. -/
def kron2 (A B : Mat) (i j : Nat) : Int :=
  A (i / 2) (j / 2) * B (i % 2) (j % 2)

/-- Exact equality of `N × N` matrices on `0 ≤ i, j < N`. -/
def matEq (N : Nat) (A B : Mat) : Prop :=
  ∀ i j, i < N → j < N → A i j = B i j

/-- Exact `SWAP` 4-tensor: `SWAP[x, y, u, v] = δ_{x,v} δ_{y,u}`. -/
def swapTensor (x y u v : Nat) : Int :=
  if x = v ∧ y = u then 1 else 0

/-- Predicate asserting an entry belongs to `{-1, 0, +1}`. -/
def isSignedEntry (z : Int) : Prop :=
  z = -1 ∨ z = 0 ∨ z = 1

theorem isSignedEntry_mul {a b : Int} (ha : isSignedEntry a) (hb : isSignedEntry b) :
    isSignedEntry (a * b) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [isSignedEntry]

/-- **Universal Kronecker Mixed-Product Law**: `(A ⊗ C)(B ⊗ D) = (AB) ⊗ (CD)` for all `N`. -/
theorem matMul_kron2 (N : Nat) (A B C D : Mat) (i j : Nat) :
    matMul (N * 2) (kron2 A C) (kron2 B D) i j =
      kron2 (matMul N A B) (matMul 2 C D) i j := by
  unfold matMul kron2
  rw [sumInt_double N]
  have hterm : ∀ k, k < N →
      (A (i / 2) (k * 2 / 2) * C (i % 2) (k * 2 % 2)) *
        (B (k * 2 / 2) (j / 2) * D (k * 2 % 2) (j % 2)) +
      (A (i / 2) ((k * 2 + 1) / 2) * C (i % 2) ((k * 2 + 1) % 2)) *
        (B ((k * 2 + 1) / 2) (j / 2) * D ((k * 2 + 1) % 2) (j % 2)) =
      (A (i / 2) k * B k (j / 2)) *
        (0 + C (i % 2) 0 * D 0 (j % 2) + C (i % 2) 1 * D 1 (j % 2)) := by
    intro k _
    have hq0 : k * 2 / 2 = k := by omega
    have hr0 : k * 2 % 2 = 0 := by omega
    have hq1 : (k * 2 + 1) / 2 = k := by omega
    have hr1 : (k * 2 + 1) % 2 = 1 := by omega
    rw [hq0, hr0, hq1, hr1, Int.zero_add]
    have h1 : A (i / 2) k * C (i % 2) 0 * (B k (j / 2) * D 0 (j % 2)) =
        (A (i / 2) k * B k (j / 2)) * (C (i % 2) 0 * D 0 (j % 2)) := by
      ac_rfl
    have h2 : A (i / 2) k * C (i % 2) 1 * (B k (j / 2) * D 1 (j % 2)) =
        (A (i / 2) k * B k (j / 2)) * (C (i % 2) 1 * D 1 (j % 2)) := by
      ac_rfl
    rw [h1, h2, ← Int.mul_add]
  rw [sumInt_congr N _ _ hterm, sumInt_mul_right]
  rfl

theorem matMul_id_left (N : Nat) (A : Mat) (i j : Nat) (hi : i < N) :
    matMul N matId A i j = A i j := by
  unfold matMul matId
  have h : ∀ k, k < N → (if i = k then (1 : Int) else 0) * A k j =
      if k = i then A i j else 0 := by
    intro k _
    by_cases hki : k = i
    · subst hki; simp
    · have hik : i ≠ k := fun h' => hki h'.symm
      simp [hki, hik]
  rw [sumInt_congr N _ _ h]
  exact sumInt_delta N i hi (A i j)

theorem matMul_id_right (N : Nat) (A : Mat) (i j : Nat) (hj : j < N) :
    matMul N A matId i j = A i j := by
  unfold matMul matId
  have h : ∀ k, k < N → A i k * (if k = j then (1 : Int) else 0) =
      if k = j then A i j else 0 := by
    intro k _
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  rw [sumInt_congr N _ _ h]
  exact sumInt_delta N j hj (A i j)

theorem matMul_scale_left (N : Nat) (c : Int) (A B : Mat) (i j : Nat) :
    matMul N (matScale c A) B i j = c * matMul N A B i j := by
  unfold matMul matScale
  rw [← sumInt_mul_left]
  exact sumInt_congr N _ _ (fun k _ => Int.mul_assoc c (A i k) (B k j))

theorem matMul_scale_right (N : Nat) (c : Int) (A B : Mat) (i j : Nat) :
    matMul N A (matScale c B) i j = c * matMul N A B i j := by
  unfold matMul matScale
  rw [← sumInt_mul_left]
  exact sumInt_congr N _ _ (fun k _ => by ac_rfl)

theorem kron2_id (i j : Nat) : kron2 matId matId i j = matId i j := by
  unfold kron2 matId
  by_cases h : i = j
  · subst h; simp
  · have hne : ¬ (i / 2 = j / 2 ∧ i % 2 = j % 2) := by omega
    by_cases hq : i / 2 = j / 2
    · have hr : i % 2 ≠ j % 2 := fun hr' => hne ⟨hq, hr'⟩
      simp [h, hq, hr]
    · simp [h, hq]

theorem kron2_trans (A B : Mat) (i j : Nat) :
    matTrans (kron2 A B) i j = kron2 (matTrans A) (matTrans B) i j := by
  rfl

/-! ### 2. Exact `2 × 2` Split Real Pauli/Clifford Base `{I, X, Z, J}` -/

/-- `2 × 2` Pauli-X matrix `[[0, 1], [1, 0]]` (`X^2 = +I`). -/
def matX (i j : Nat) : Int :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

/-- `2 × 2` Pauli-Z matrix `[[1, 0], [0, -1]]` (`Z^2 = +I`). -/
def matZ (i j : Nat) : Int :=
  if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

/-- `2 × 2` Symplectic `J` matrix `[[0, -1], [1, 0]]` (`J^2 = -I`, `J^T = -J`). -/
def matJ (i j : Nat) : Int :=
  if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

theorem matX_sq (i j : Nat) (hi : i < 2) (hj : j < 2) :
    matMul 2 matX matX i j = matId i j := by
  unfold matMul sumInt matX matId
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide

theorem matZ_sq (i j : Nat) (hi : i < 2) (hj : j < 2) :
    matMul 2 matZ matZ i j = matId i j := by
  unfold matMul sumInt matZ matId
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide

theorem matJ_sq (i j : Nat) (hi : i < 2) (hj : j < 2) :
    matMul 2 matJ matJ i j = matScale (-1) matId i j := by
  unfold matMul sumInt matJ matScale matId
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide

theorem matXZ_anticomm (i j : Nat) (hi : i < 2) (hj : j < 2) :
    matMul 2 matX matZ i j + matMul 2 matZ matX i j = 0 := by
  unfold matMul sumInt matX matZ
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide

theorem matXJ_anticomm (i j : Nat) (hi : i < 2) (hj : j < 2) :
    matMul 2 matX matJ i j + matMul 2 matJ matX i j = 0 := by
  unfold matMul sumInt matX matJ
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide

theorem matZJ_anticomm (i j : Nat) (hi : i < 2) (hj : j < 2) :
    matMul 2 matZ matJ i j + matMul 2 matJ matZ i j = 0 := by
  unfold matMul sumInt matZ matJ
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide

theorem matX_trans (i j : Nat) : matTrans matX i j = matX i j := by
  unfold matTrans matX
  by_cases h1 : j = 0 ∧ i = 1 <;> by_cases h2 : j = 1 ∧ i = 0 <;> simp_all [and_comm, or_comm]

theorem matZ_trans (i j : Nat) : matTrans matZ i j = matZ i j := by
  unfold matTrans matZ
  by_cases h1 : j = 0 ∧ i = 0 <;> by_cases h2 : j = 1 ∧ i = 1 <;> simp_all [and_comm]

theorem matJ_trans (i j : Nat) : matTrans matJ i j = matScale (-1) matJ i j := by
  unfold matTrans matJ matScale
  by_cases h1 : i = 0 ∧ j = 1
  · rcases h1 with ⟨rfl, rfl⟩; decide
  · by_cases h2 : i = 1 ∧ j = 0
    · rcases h2 with ⟨rfl, rfl⟩; decide
    · have h1' : ¬ (j = 0 ∧ i = 1) := fun ⟨a, b⟩ => h2 ⟨b, a⟩
      have h2' : ¬ (j = 1 ∧ i = 0) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
      simp [h1, h2, h1', h2']

theorem matXZJ_eq_neg_id (i j : Nat) (hi : i < 2) (hj : j < 2) :
    matMul 2 (matMul 2 matX matZ) matJ i j = matScale (-1) matId i j := by
  unfold matMul sumInt matX matZ matJ matScale matId
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide

theorem base_entries_signed (i j : Nat) :
    isSignedEntry (matId i j) ∧ isSignedEntry (matX i j) ∧
      isSignedEntry (matZ i j) ∧ isSignedEntry (matJ i j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold matId isSignedEntry; split <;> simp
  · unfold matX isSignedEntry; split <;> simp
  · unfold matZ isSignedEntry
    split
    · simp
    · split <;> simp
  · unfold matJ isSignedEntry
    split
    · simp
    · split <;> simp

/-! ### 3. Universal Split Real Clifford Algebra `Cl_{m+1, m}(ℝ)` Generators (ALL `m ≥ 1`) -/

/-- Exact split signature of generator `a`: `+1` for `a = 0` or odd `a`, `-1` for even `a ≥ 2`. -/
def cliffordSign (a : Nat) : Int :=
  if a = 0 ∨ a % 2 = 1 then 1 else -1

/-- Exact recursive construction of the `2m + 1` generators of `Cl_{m+1, m}(ℝ) ≅ M_{2^m}(ℝ)`,
    matching the recursive split-signature construction with explicit integer matrices. -/
def cliffordGen : Nat → Nat → Mat
  | 0, _ => matZero
  | 1, a =>
      if a = 0 then matX
      else if a = 1 then matZ
      else if a = 2 then matJ
      else matZero
  | m + 2, a =>
      if a < 2 * (m + 1) + 1 then kron2 (cliffordGen (m + 1) a) matZ
      else if a = 2 * (m + 1) + 1 then kron2 matId matX
      else if a = 2 * (m + 1) + 2 then kron2 matId matJ
      else matZero

private theorem pow2_succ_eq (m : Nat) : 2 ^ (m + 1) = 2 ^ m * 2 := by
  rw [Nat.pow_succ]

private theorem cliffordGen_step_lt (r a : Nat) (h : a < 2 * (r + 1) + 1) :
    cliffordGen (r + 2) a = kron2 (cliffordGen (r + 1) a) matZ := by
  rw [cliffordGen]
  simp [h]

private theorem cliffordGen_step_eq1 (r : Nat) :
    cliffordGen (r + 2) (2 * (r + 1) + 1) = kron2 matId matX := by
  rw [cliffordGen]
  have h1 : ¬ (2 * (r + 1) + 1 < 2 * (r + 1) + 1) := by omega
  simp [h1]

private theorem cliffordGen_step_eq2 (r : Nat) :
    cliffordGen (r + 2) (2 * (r + 1) + 2) = kron2 matId matJ := by
  rw [cliffordGen]
  have h1 : ¬ (2 * (r + 1) + 2 < 2 * (r + 1) + 1) := by omega
  simp [h1]

private theorem cliffordSign_odd (r : Nat) : cliffordSign (2 * (r + 1) + 1) = 1 := by
  unfold cliffordSign
  have h : (2 * (r + 1) + 1) % 2 = 1 := by omega
  simp [h]

private theorem cliffordSign_even_ge2 (r : Nat) : cliffordSign (2 * (r + 1) + 2) = -1 := by
  unfold cliffordSign
  simp

/-- **Universal Signed-Entry Theorem (ALL `m ≥ 1`)**:
    Every entry of every generator `γ_a` of `Cl_{m+1, m}` lies strictly in `{-1, 0, +1}`. -/
theorem cliffordGen_entry_in_pm1_zero (m a i j : Nat) :
    isSignedEntry (cliffordGen m a i j) := by
  induction m generalizing a i j with
  | zero => simp [cliffordGen, matZero, isSignedEntry]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [cliffordGen]
      split
      · exact (base_entries_signed i j).2.1
      · split
        · exact (base_entries_signed i j).2.2.1
        · split
          · exact (base_entries_signed i j).2.2.2
          · simp [matZero, isSignedEntry]
    | succ r =>
      simp only [cliffordGen]
      split
      · exact isSignedEntry_mul (ih a (i / 2) (j / 2)) (base_entries_signed (i % 2) (j % 2)).2.2.1
      · split
        · exact isSignedEntry_mul (base_entries_signed (i / 2) (j / 2)).1
            (base_entries_signed (i % 2) (j % 2)).2.1
        · split
          · exact isSignedEntry_mul (base_entries_signed (i / 2) (j / 2)).1
              (base_entries_signed (i % 2) (j % 2)).2.2.2
          · simp [matZero, isSignedEntry]

/-- **Universal Involutive Square Theorem (ALL `m ≥ 1`)**:
    `γ_a^2 = cliffordSign a • I_{2^m}` (exact split signature `(m+1, m)`). -/
theorem cliffordGen_sq (m : Nat) (hm : 1 ≤ m) (a : Nat) (ha : a < 2 * m + 1)
    (i j : Nat) (hi : i < 2 ^ m) (hj : j < 2 ^ m) :
    matMul (2 ^ m) (cliffordGen m a) (cliffordGen m a) i j =
      matScale (cliffordSign a) matId i j := by
  induction m generalizing a i j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases ha3 with rfl | rfl | rfl
      · change matMul 2 matX matX i j = 1 * matId i j
        rw [Int.one_mul]; exact matX_sq i j hi hj
      · change matMul 2 matZ matZ i j = 1 * matId i j
        rw [Int.one_mul]; exact matZ_sq i j hi hj
      · change matMul 2 matJ matJ i j = matScale (-1) matId i j
        exact matJ_sq i j hi hj
    | succ r =>
      have hi' : i / 2 < 2 ^ (r + 1) := by rw [pow2_succ_eq] at hi; omega
      have hj' : j / 2 < 2 ^ (r + 1) := by rw [pow2_succ_eq] at hj; omega
      have hri : i % 2 < 2 := Nat.mod_lt i (by omega)
      have hrj : j % 2 < 2 := Nat.mod_lt j (by omega)
      by_cases hlt : a < 2 * (r + 1) + 1
      · rw [cliffordGen_step_lt r a hlt, pow2_succ_eq, matMul_kron2]
        unfold kron2
        rw [ih (by omega) a hlt (i / 2) (j / 2) hi' hj', matZ_sq (i % 2) (j % 2) hri hrj]
        unfold matScale
        rw [Int.mul_assoc]
        have hid := kron2_id i j
        unfold kron2 at hid
        rw [hid]
      · by_cases heq1 : a = 2 * (r + 1) + 1
        · subst heq1
          rw [cliffordGen_step_eq1 r, pow2_succ_eq, matMul_kron2]
          unfold kron2
          rw [matMul_id_left (2 ^ (r + 1)) matId (i / 2) (j / 2) hi',
              matX_sq (i % 2) (j % 2) hri hrj]
          have hid := kron2_id i j
          unfold kron2 at hid
          rw [hid, cliffordSign_odd r]
          simp [matScale]
        · have heq2 : a = 2 * (r + 1) + 2 := by omega
          subst heq2
          rw [cliffordGen_step_eq2 r, pow2_succ_eq, matMul_kron2]
          unfold kron2
          rw [matMul_id_left (2 ^ (r + 1)) matId (i / 2) (j / 2) hi',
              matJ_sq (i % 2) (j % 2) hri hrj, cliffordSign_even_ge2 r]
          have hid := kron2_id i j
          unfold kron2 at hid
          unfold matScale
          rw [← hid]
          ac_rfl

/-- **Universal Pairwise Anticommutation Theorem (ALL `m ≥ 1`)**:
    For all `a ≠ b < 2m + 1`, `γ_a γ_b + γ_b γ_a = 0`. -/
theorem cliffordGen_anticomm (m : Nat) (hm : 1 ≤ m) (a b : Nat)
    (ha : a < 2 * m + 1) (hb : b < 2 * m + 1) (hab : a ≠ b)
    (i j : Nat) (hi : i < 2 ^ m) (hj : j < 2 ^ m) :
    matMul (2 ^ m) (cliffordGen m a) (cliffordGen m b) i j +
      matMul (2 ^ m) (cliffordGen m b) (cliffordGen m a) i j = 0 := by
  induction m generalizing a b i j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      have hb3 : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases ha3 with rfl | rfl | rfl <;> rcases hb3 with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact matXZ_anticomm i j hi hj
      · exact matXJ_anticomm i j hi hj
      · rw [Int.add_comm]; exact matXZ_anticomm i j hi hj
      · exact absurd rfl hab
      · exact matZJ_anticomm i j hi hj
      · rw [Int.add_comm]; exact matXJ_anticomm i j hi hj
      · rw [Int.add_comm]; exact matZJ_anticomm i j hi hj
      · exact absurd rfl hab
    | succ r =>
      have hi' : i / 2 < 2 ^ (r + 1) := by rw [pow2_succ_eq] at hi; omega
      have hj' : j / 2 < 2 ^ (r + 1) := by rw [pow2_succ_eq] at hj; omega
      have hri : i % 2 < 2 := Nat.mod_lt i (by omega)
      have hrj : j % 2 < 2 := Nat.mod_lt j (by omega)
      have h1 : 2 ^ (r + 2) = 2 ^ (r + 1) * 2 := pow2_succ_eq (r + 1)
      by_cases ha_lt : a < 2 * (r + 1) + 1 <;> by_cases hb_lt : b < 2 * (r + 1) + 1
      · rw [cliffordGen_step_lt r a ha_lt, cliffordGen_step_lt r b hb_lt, h1,
          matMul_kron2, matMul_kron2]
        unfold kron2
        rw [matZ_sq (i % 2) (j % 2) hri hrj, ← Int.add_mul,
            ih (by omega) a b ha_lt hb_lt hab (i / 2) (j / 2) hi' hj', Int.zero_mul]
      · by_cases hb1 : b = 2 * (r + 1) + 1
        · subst hb1
          rw [cliffordGen_step_lt r a ha_lt, cliffordGen_step_eq1 r, h1, matMul_kron2, matMul_kron2]
          unfold kron2
          rw [matMul_id_right (2 ^ (r + 1)) _ (i / 2) (j / 2) hj',
              matMul_id_left (2 ^ (r + 1)) _ (i / 2) (j / 2) hi',
              ← Int.mul_add, Int.add_comm (matMul 2 matZ matX _ _),
              matXZ_anticomm (i % 2) (j % 2) hri hrj, Int.mul_zero]
        · have hb2 : b = 2 * (r + 1) + 2 := by omega
          subst hb2
          rw [cliffordGen_step_lt r a ha_lt, cliffordGen_step_eq2 r, h1, matMul_kron2, matMul_kron2]
          unfold kron2
          rw [matMul_id_right (2 ^ (r + 1)) _ (i / 2) (j / 2) hj',
              matMul_id_left (2 ^ (r + 1)) _ (i / 2) (j / 2) hi',
              ← Int.mul_add, matZJ_anticomm (i % 2) (j % 2) hri hrj, Int.mul_zero]
      · by_cases ha1 : a = 2 * (r + 1) + 1
        · subst ha1
          rw [cliffordGen_step_eq1 r, cliffordGen_step_lt r b hb_lt, h1, matMul_kron2, matMul_kron2]
          unfold kron2
          rw [matMul_id_left (2 ^ (r + 1)) _ (i / 2) (j / 2) hi',
              matMul_id_right (2 ^ (r + 1)) _ (i / 2) (j / 2) hj',
              ← Int.mul_add, matXZ_anticomm (i % 2) (j % 2) hri hrj, Int.mul_zero]
        · have ha2 : a = 2 * (r + 1) + 2 := by omega
          subst ha2
          rw [cliffordGen_step_eq2 r, cliffordGen_step_lt r b hb_lt, h1, matMul_kron2, matMul_kron2]
          unfold kron2
          rw [matMul_id_left (2 ^ (r + 1)) _ (i / 2) (j / 2) hi',
              matMul_id_right (2 ^ (r + 1)) _ (i / 2) (j / 2) hj',
              ← Int.mul_add, Int.add_comm (matMul 2 matJ matZ _ _),
              matZJ_anticomm (i % 2) (j % 2) hri hrj, Int.mul_zero]
      · have ha12 : a = 2 * (r + 1) + 1 ∨ a = 2 * (r + 1) + 2 := by omega
        have hb12 : b = 2 * (r + 1) + 1 ∨ b = 2 * (r + 1) + 2 := by omega
        rcases ha12 with rfl | rfl <;> rcases hb12 with rfl | rfl
        · exact absurd rfl hab
        · rw [cliffordGen_step_eq1 r, cliffordGen_step_eq2 r, h1, matMul_kron2, matMul_kron2]
          unfold kron2
          rw [matMul_id_left (2 ^ (r + 1)) matId (i / 2) (j / 2) hi',
              ← Int.mul_add, matXJ_anticomm (i % 2) (j % 2) hri hrj, Int.mul_zero]
        · rw [cliffordGen_step_eq2 r, cliffordGen_step_eq1 r, h1, matMul_kron2, matMul_kron2]
          unfold kron2
          rw [matMul_id_left (2 ^ (r + 1)) matId (i / 2) (j / 2) hi',
              ← Int.mul_add, Int.add_comm (matMul 2 matJ matX _ _),
              matXJ_anticomm (i % 2) (j % 2) hri hrj, Int.mul_zero]
        · exact absurd rfl hab

/-- **Universal Transpose Symmetry Law (ALL `m ≥ 1`)**:
    `γ_a^T = cliffordSign a • γ_a` (`+1` symmetric for `a=0` or odd `a`,
    `-1` skew for even `a ≥ 2`). -/
theorem cliffordGen_trans (m : Nat) (hm : 1 ≤ m) (a : Nat) (ha : a < 2 * m + 1) (i j : Nat) :
    matTrans (cliffordGen m a) i j = matScale (cliffordSign a) (cliffordGen m a) i j := by
  induction m generalizing a i j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases ha3 with rfl | rfl | rfl
      · change matTrans matX i j = 1 * matX i j
        rw [Int.one_mul]; exact matX_trans i j
      · change matTrans matZ i j = 1 * matZ i j
        rw [Int.one_mul]; exact matZ_trans i j
      · change matTrans matJ i j = matScale (-1) matJ i j
        exact matJ_trans i j
    | succ r =>
      by_cases hlt : a < 2 * (r + 1) + 1
      · rw [cliffordGen_step_lt r a hlt, kron2_trans]
        unfold kron2
        rw [ih (by omega) a hlt (i / 2) (j / 2), matZ_trans (i % 2) (j % 2)]
        unfold matScale
        exact Int.mul_assoc _ _ _
      · by_cases heq1 : a = 2 * (r + 1) + 1
        · subst heq1
          rw [cliffordGen_step_eq1 r, kron2_trans, cliffordSign_odd r]
          unfold kron2 matScale
          have hidT : matTrans matId (i / 2) (j / 2) = matId (i / 2) (j / 2) := by
            unfold matTrans matId; by_cases h : i / 2 = j / 2 <;> simp [h, eq_comm]
          rw [hidT, matX_trans (i % 2) (j % 2), Int.one_mul]
        · have heq2 : a = 2 * (r + 1) + 2 := by omega
          subst heq2
          rw [cliffordGen_step_eq2 r, kron2_trans, cliffordSign_even_ge2 r]
          unfold kron2 matScale
          have hidT : matTrans matId (i / 2) (j / 2) = matId (i / 2) (j / 2) := by
            unfold matTrans matId; by_cases h : i / 2 = j / 2 <;> simp [h, eq_comm]
          rw [hidT, matJ_trans (i % 2) (j % 2)]
          change matId (i / 2) (j / 2) * (-1 * matJ (i % 2) (j % 2)) =
            -1 * (matId (i / 2) (j / 2) * matJ (i % 2) (j % 2))
          ac_rfl

/-- **Universal Orthogonality Theorem (ALL `m ≥ 1`)**:
    Every split real Clifford generator is an exact orthogonal signed-permutation matrix:
    `γ_a^T γ_a = I`. -/
theorem cliffordGen_orthog (m : Nat) (hm : 1 ≤ m) (a : Nat) (ha : a < 2 * m + 1)
    (i j : Nat) (hi : i < 2 ^ m) (hj : j < 2 ^ m) :
    matMul (2 ^ m) (matTrans (cliffordGen m a)) (cliffordGen m a) i j = matId i j := by
  have hT : ∀ k, k < 2 ^ m →
      matTrans (cliffordGen m a) i k * cliffordGen m a k j =
        matScale (cliffordSign a) (cliffordGen m a) i k * cliffordGen m a k j := by
    intro k _
    rw [cliffordGen_trans m hm a ha i k]
  unfold matMul
  rw [sumInt_congr (2 ^ m) _ _ hT]
  change matMul (2 ^ m) (matScale (cliffordSign a) (cliffordGen m a))
    (cliffordGen m a) i j = matId i j
  rw [matMul_scale_left, cliffordGen_sq m hm a ha i j hi hj]
  unfold matScale cliffordSign
  split <;> omega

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
      have hi' : i / 2 < 2 ^ (r + 1) := by rw [pow2_succ_eq] at hi; omega
      rw [pow2_succ_eq]
      unfold cliffordPermCol
      split
      · have hlt := ih (by omega) a (by assumption) (i / 2) hi'
        omega
      · omega

private theorem matZ_bit_pm1 (p : Nat) (hp : p < 2) : matZ p p = 1 ∨ matZ p p = -1 := by
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> decide

private theorem matZ_bit_zero (p q : Nat) (hp : p < 2) (hq : q < 2) (hne : q ≠ p) :
    matZ p q = 0 := by
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> first | omega | decide

private theorem matX_bit_one (p : Nat) (hp : p < 2) : matX p (1 - p) = 1 := by
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> decide

private theorem matX_bit_zero (p q : Nat) (hp : p < 2) (hq : q < 2) (hne : q ≠ 1 - p) :
    matX p q = 0 := by
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> first | omega | decide

private theorem matJ_bit_pm1 (p : Nat) (hp : p < 2) : matJ p (1 - p) = 1 ∨ matJ p (1 - p) = -1 := by
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> decide

private theorem matJ_bit_zero (p q : Nat) (hp : p < 2) (hq : q < 2) (hne : q ≠ 1 - p) :
    matJ p q = 0 := by
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> first | omega | decide

/-- **Universal Signed-Permutation Support Theorem (ALL `m ≥ 1`)**:
    In every row `i < 2^m` of `γ_a`, the entry at `j = cliffordPermCol m a i` is `±1`
    and every other entry `j ≠ cliffordPermCol m a i` is strictly `0`! -/
theorem cliffordGen_signed_perm_row (m : Nat) (hm : 1 ≤ m) (a : Nat) (ha : a < 2 * m + 1)
    (i j : Nat) (hi : i < 2 ^ m) (hj : j < 2 ^ m) :
    (j = cliffordPermCol m a i → (cliffordGen m a i j = 1 ∨ cliffordGen m a i j = -1)) ∧
    (j ≠ cliffordPermCol m a i → cliffordGen m a i j = 0) := by
  induction m generalizing a i j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases ha3 with rfl | rfl | rfl <;>
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
        simp [cliffordGen, cliffordPermCol, matX, matZ, matJ]
    | succ r =>
      have hi' : i / 2 < 2 ^ (r + 1) := by rw [pow2_succ_eq] at hi; omega
      have hj' : j / 2 < 2 ^ (r + 1) := by rw [pow2_succ_eq] at hj; omega
      have hri : i % 2 < 2 := Nat.mod_lt i (by omega)
      have hrj : j % 2 < 2 := Nat.mod_lt j (by omega)
      by_cases hlt : a < 2 * (r + 1) + 1
      · rw [cliffordGen_step_lt r a hlt]
        have hperm : cliffordPermCol (r + 2) a i =
            cliffordPermCol (r + 1) a (i / 2) * 2 + (i % 2) := by
          rw [cliffordPermCol]; simp [hlt]
        rw [hperm]
        unfold kron2
        have hih := ih (by omega) a hlt (i / 2) (j / 2) hi' hj'
        constructor
        · intro heq
          have hq : j / 2 = cliffordPermCol (r + 1) a (i / 2) := by omega
          have hr : j % 2 = i % 2 := by omega
          rw [hr]
          rcases hih.1 hq with hA | hA <;>
            rcases matZ_bit_pm1 (i % 2) hri with hB | hB <;> simp [hA, hB]
        · intro hne
          by_cases hq : j / 2 = cliffordPermCol (r + 1) a (i / 2)
          · have hr : j % 2 ≠ i % 2 := by omega
            rw [matZ_bit_zero (i % 2) (j % 2) hri hrj hr, Int.mul_zero]
          · rw [hih.2 hq, Int.zero_mul]
      · have hperm : cliffordPermCol (r + 2) a i = (i / 2) * 2 + (1 - i % 2) := by
          unfold cliffordPermCol; simp [hlt]
        by_cases heq1 : a = 2 * (r + 1) + 1
        · subst heq1
          rw [cliffordGen_step_eq1 r, hperm]
          unfold kron2
          constructor
          · intro heq
            have hq : i / 2 = j / 2 := by omega
            have hr : j % 2 = 1 - i % 2 := by omega
            rw [hr, matX_bit_one (i % 2) hri]
            simp [matId, hq]
          · intro hne
            by_cases hq : i / 2 = j / 2
            · have hr : j % 2 ≠ 1 - i % 2 := by omega
              rw [matX_bit_zero (i % 2) (j % 2) hri hrj hr, Int.mul_zero]
            · simp [matId, hq]
        · have heq2 : a = 2 * (r + 1) + 2 := by omega
          subst heq2
          rw [cliffordGen_step_eq2 r, hperm]
          unfold kron2
          constructor
          · intro heq
            have hq : i / 2 = j / 2 := by omega
            have hr : j % 2 = 1 - i % 2 := by omega
            rw [hr]
            have hid : matId (i / 2) (j / 2) = 1 := by simp [matId, hq]
            rw [hid, Int.one_mul]
            exact matJ_bit_pm1 (i % 2) hri
          · intro hne
            by_cases hq : i / 2 = j / 2
            · have hr : j % 2 ≠ 1 - i % 2 := by omega
              rw [matJ_bit_zero (i % 2) (j % 2) hri hrj hr, Int.mul_zero]
            · simp [matId, hq]

/-! ### 4. Universal Pauli-Clifford Fierz Completeness Theorem (ALL `m ≥ 0`) -/

/-- `4` real Pauli basis matrices on `2 × 2`: `0 ↦ I, 1 ↦ X, 2 ↦ Z, 3 ↦ J`. -/
def pauli2 (p : Nat) : Mat :=
  if p = 0 then matId
  else if p = 1 then matX
  else if p = 2 then matZ
  else matJ

/-- Exact inverses of the `4` real Pauli matrices (`J^{-1} = -J`, others self-inverse). -/
def pauli2Inv (p : Nat) : Mat :=
  if p = 3 then matScale (-1) matJ else pauli2 p

theorem pauli2_fierz_completeness (x y u v : Nat) (hx : x < 2) (hy : y < 2)
    (hu : u < 2) (hv : v < 2) :
    sumInt 4 (fun p => pauli2 p x u * pauli2Inv p y v) = 2 * swapTensor x y u v := by
  unfold sumInt pauli2 pauli2Inv matId matX matZ matJ matScale swapTensor
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;>
    rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;>
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;>
    rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

/-- `m`-fold Kronecker product of `{I, X, Z, J}` indexed by `idx ∈ {0, ..., 4^m - 1}`. -/
def pauliTensor : Nat → Nat → Mat
  | 0, _ => matId
  | m + 1, idx => kron2 (pauliTensor m (idx / 4)) (pauli2 (idx % 4))

/-- Exact inverse `m`-fold Kronecker product `P_idx^{-1}`. -/
def pauliTensorInv : Nat → Nat → Mat
  | 0, _ => matId
  | m + 1, idx => kron2 (pauliTensorInv m (idx / 4)) (pauli2Inv (idx % 4))

/-- Exact Fierz sum `∑_{idx=0}^{4^m - 1} P_idx(x, u) * P_idx^{-1}(y, v)`. -/
def pauliFierzSum (m x y u v : Nat) : Int :=
  sumInt (4 ^ m) (fun idx => pauliTensor m idx x u * pauliTensorInv m idx y v)

private theorem quad_factor_int (A B p0 q0 p1 q1 p2 q2 p3 q3 : Int) :
    (A * p0) * (B * q0) + (A * p1) * (B * q1) + (A * p2) * (B * q2) + (A * p3) * (B * q3) =
      (A * B) * (p0 * q0 + p1 * q1 + p2 * q2 + p3 * q3) := by
  have e0 : (A * p0) * (B * q0) = (A * B) * (p0 * q0) := by ac_rfl
  have e1 : (A * p1) * (B * q1) = (A * B) * (p1 * q1) := by ac_rfl
  have e2 : (A * p2) * (B * q2) = (A * B) * (p2 * q2) := by ac_rfl
  have e3 : (A * p3) * (B * q3) = (A * B) * (p3 * q3) := by ac_rfl
  rw [e0, e1, e2, e3, ← Int.mul_add, ← Int.mul_add, ← Int.mul_add]

/-- **UNIVERSAL FIERZ COMPLETENESS THEOREM (ALL `m ≥ 0`)**:
    For EVERY `m ≥ 0` and ALL `x, y, u, v < 2^m`, the `4^m` real Pauli-Clifford basis operators
    reconstruct `2^m · SWAP_{2^m}` bit-for-bit! -/
theorem pauli_fierz_completeness_all_m (m x y u v : Nat)
    (hx : x < 2 ^ m) (hy : y < 2 ^ m) (hu : u < 2 ^ m) (hv : v < 2 ^ m) :
    pauliFierzSum m x y u v = ((2 ^ m : Nat) : Int) * swapTensor x y u v := by
  induction m generalizing x y u v with
  | zero =>
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    have hu0 : u = 0 := by omega
    have hv0 : v = 0 := by omega
    subst hx0; subst hy0; subst hu0; subst hv0
    decide
  | succ k ih =>
    unfold pauliFierzSum
    have h4 : 4 ^ (k + 1) = 4 ^ k * 4 := Nat.pow_succ 4 k
    rw [h4, sumInt_quad (4 ^ k)]
    have hterm : ∀ q, q < 4 ^ k →
        pauliTensor (k + 1) (q * 4) x u * pauliTensorInv (k + 1) (q * 4) y v +
        pauliTensor (k + 1) (q * 4 + 1) x u * pauliTensorInv (k + 1) (q * 4 + 1) y v +
        pauliTensor (k + 1) (q * 4 + 2) x u * pauliTensorInv (k + 1) (q * 4 + 2) y v +
        pauliTensor (k + 1) (q * 4 + 3) x u * pauliTensorInv (k + 1) (q * 4 + 3) y v =
        (pauliTensor k q (x / 2) (u / 2) * pauliTensorInv k q (y / 2) (v / 2)) *
          sumInt 4 (fun p => pauli2 p (x % 2) (u % 2) * pauli2Inv p (y % 2) (v % 2)) := by
      intro q _
      simp only [pauliTensor, pauliTensorInv, kron2, sumInt]
      have hq0 : q * 4 / 4 = q := by omega
      have hr0 : q * 4 % 4 = 0 := by omega
      have hq1 : (q * 4 + 1) / 4 = q := by omega
      have hr1 : (q * 4 + 1) % 4 = 1 := by omega
      have hq2 : (q * 4 + 2) / 4 = q := by omega
      have hr2 : (q * 4 + 2) % 4 = 2 := by omega
      have hq3 : (q * 4 + 3) / 4 = q := by omega
      have hr3 : (q * 4 + 3) % 4 = 3 := by omega
      rw [hq0, hr0, hq1, hr1, hq2, hr2, hq3, hr3, Int.zero_add]
      exact quad_factor_int _ _ _ _ _ _ _ _ _ _
    rw [sumInt_congr (4 ^ k) _ _ hterm, sumInt_mul_right]
    have hx' : x / 2 < 2 ^ k := by rw [pow2_succ_eq] at hx; omega
    have hy' : y / 2 < 2 ^ k := by rw [pow2_succ_eq] at hy; omega
    have hu' : u / 2 < 2 ^ k := by rw [pow2_succ_eq] at hu; omega
    have hv' : v / 2 < 2 ^ k := by rw [pow2_succ_eq] at hv; omega
    change pauliFierzSum k (x / 2) (y / 2) (u / 2) (v / 2) *
        sumInt 4 (fun p => pauli2 p (x % 2) (u % 2) * pauli2Inv p (y % 2) (v % 2)) = _
    rw [ih (x / 2) (y / 2) (u / 2) (v / 2) hx' hy' hu' hv',
        pauli2_fierz_completeness (x % 2) (y % 2) (u % 2) (v % 2)
          (Nat.mod_lt x (by omega)) (Nat.mod_lt y (by omega))
          (Nat.mod_lt u (by omega)) (Nat.mod_lt v (by omega))]
    have hsw : swapTensor (x / 2) (y / 2) (u / 2) (v / 2) *
        swapTensor (x % 2) (y % 2) (u % 2) (v % 2) = swapTensor x y u v := by
      unfold swapTensor
      by_cases h : x = v ∧ y = u
      · rcases h with ⟨rfl, rfl⟩; simp
      · have hne : ¬ ((x / 2 = v / 2 ∧ y / 2 = u / 2) ∧ (x % 2 = v % 2 ∧ y % 2 = u % 2)) := by omega
        by_cases h1 : x / 2 = v / 2 ∧ y / 2 = u / 2
        · have h2 : ¬ (x % 2 = v % 2 ∧ y % 2 = u % 2) := fun hh => hne ⟨h1, hh⟩
          simp [h, h1, h2]
        · simp [h, h1]
    have hpow : ((2 ^ (k + 1) : Nat) : Int) = ((2 ^ k : Nat) : Int) * 2 := by
      rw [Nat.pow_succ, Int.natCast_mul]; rfl
    rw [hpow, ← hsw]
    ac_rfl

/-! ### 5. Exact Symbolic Pauli-Group Algebra & Clifford Blade Bijection (`m = 1, 2, 3`) -/

/-- Exact projective multiplication of two `2 × 2` Pauli indices `{0:I, 1:X, 2:Z, 3:J}`:
    returns `(sign, index)` such that `pauli2 a * pauli2 b = sign • pauli2 idx`. -/
def pauli2MulSpec (a b : Nat) : Int × Nat :=
  match a, b with
  | 0, q => (1, q)
  | p, 0 => (1, p)
  | 1, 1 => (1, 0)
  | 1, 2 => (1, 3)    -- X Z = J
  | 1, 3 => (1, 2)    -- X J = Z
  | 2, 1 => (-1, 3)   -- Z X = -J
  | 2, 2 => (1, 0)
  | 2, 3 => (-1, 1)   -- Z J = -X
  | 3, 1 => (-1, 2)   -- J X = -Z
  | 3, 2 => (1, 1)    -- J Z = X
  | 3, 3 => (-1, 0)   -- J^2 = -I
  | _, _ => (0, 0)

theorem pauli2_mul_spec_correct (a b : Nat) (ha : a < 4) (hb : b < 4)
    (i j : Nat) (hi : i < 2) (hj : j < 2) :
    matMul 2 (pauli2 a) (pauli2 b) i j =
      (pauli2MulSpec a b).1 * pauli2 (pauli2MulSpec a b).2 i j := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide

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
      rcases ha4 with h | h | h | h <;> rcases hb4 with g | g | g | g <;> simp [h, g, pauli2MulSpec]
    rw [Nat.pow_succ]
    omega

theorem pauliTensor_mul_spec_correct (m a b : Nat) (ha : a < 4 ^ m) (hb : b < 4 ^ m)
    (i j : Nat) (hi : i < 2 ^ m) (hj : j < 2 ^ m) :
    matMul (2 ^ m) (pauliTensor m a) (pauliTensor m b) i j =
      (pauliTensorMulSpec m a b).1 * pauliTensor m (pauliTensorMulSpec m a b).2 i j := by
  induction m generalizing a b i j with
  | zero =>
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    simp [pauliTensor, pauliTensorMulSpec, matMul, sumInt, matId]
  | succ k ih =>
    have ha' : a / 4 < 4 ^ k := by rw [Nat.pow_succ] at ha; omega
    have hb' : b / 4 < 4 ^ k := by rw [Nat.pow_succ] at hb; omega
    have hi' : i / 2 < 2 ^ k := by rw [pow2_succ_eq] at hi; omega
    have hj' : j / 2 < 2 ^ k := by rw [pow2_succ_eq] at hj; omega
    have hri : i % 2 < 2 := Nat.mod_lt i (by omega)
    have hrj : j % 2 < 2 := Nat.mod_lt j (by omega)
    simp only [pauliTensor, pauliTensorMulSpec]
    rw [pow2_succ_eq, matMul_kron2]
    unfold kron2
    rw [ih (a / 4) (b / 4) ha' hb' (i / 2) (j / 2) hi' hj',
        pauli2_mul_spec_correct (a % 4) (b % 4) (Nat.mod_lt a (by omega)) (Nat.mod_lt b (by omega))
          (i % 2) (j % 2) hri hrj]
    have h2lt : (pauli2MulSpec (a % 4) (b % 4)).2 < 4 := by
      have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
      have hb4 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases ha4 with h | h | h | h <;> rcases hb4 with g | g | g | g <;> simp [h, g, pauli2MulSpec]
    have hq : ((pauliTensorMulSpec k (a / 4) (b / 4)).2 * 4 +
        (pauli2MulSpec (a % 4) (b % 4)).2) / 4 =
        (pauliTensorMulSpec k (a / 4) (b / 4)).2 := by omega
    have hr : ((pauliTensorMulSpec k (a / 4) (b / 4)).2 * 4 +
        (pauli2MulSpec (a % 4) (b % 4)).2) % 4 =
        (pauli2MulSpec (a % 4) (b % 4)).2 := by omega
    rw [hq, hr]
    ac_rfl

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
  have h1 : ¬ (2 * (r + 1) + 1 < 2 * (r + 1) + 1) := by omega
  simp [h1]

private theorem cliffordGenPauliIdx_step_eq2 (r : Nat) :
    cliffordGenPauliIdx (r + 2) (2 * (r + 1) + 2) = 3 := by
  rw [cliffordGenPauliIdx]
  have h1 : ¬ (2 * (r + 1) + 2 < 2 * (r + 1) + 1) := by omega
  simp [h1]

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

theorem pauliTensor_zero_eq_id (m i j : Nat) : pauliTensor m 0 i j = matId i j := by
  induction m generalizing i j with
  | zero => rfl
  | succ k ih =>
    simp only [pauliTensor, Nat.zero_div, Nat.zero_mod, pauli2, ↓reduceIte]
    unfold kron2
    rw [ih (i / 2) (j / 2)]
    exact kron2_id i j

/-- Exact identification `cliffordGen m a = pauliTensor m (cliffordGenPauliIdx m a)`
    for ALL `m ≥ 1`. -/
theorem cliffordGen_eq_pauliTensor (m : Nat) (hm : 1 ≤ m) (a : Nat) (ha : a < 2 * m + 1)
    (i j : Nat) (hi : i < 2 ^ m) (hj : j < 2 ^ m) :
    cliffordGen m a i j = pauliTensor m (cliffordGenPauliIdx m a) i j := by
  induction m generalizing a i j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hi0 : i / 2 = 0 := by omega
      have hj0 : j / 2 = 0 := by omega
      have hri : i % 2 = i := by omega
      have hrj : j % 2 = j := by omega
      have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases ha3 with rfl | rfl | rfl <;>
        simp [cliffordGen, cliffordGenPauliIdx, pauliTensor, pauli2,
          kron2, matId, hi0, hj0, hri, hrj]
    | succ r =>
      have hi' : i / 2 < 2 ^ (r + 1) := by rw [pow2_succ_eq] at hi; omega
      have hj' : j / 2 < 2 ^ (r + 1) := by rw [pow2_succ_eq] at hj; omega
      by_cases hlt : a < 2 * (r + 1) + 1
      · rw [cliffordGen_step_lt r a hlt, cliffordGenPauliIdx_step_lt r a hlt]
        rw [pauliTensor]
        have hq : (cliffordGenPauliIdx (r + 1) a * 4 + 2) / 4 =
            cliffordGenPauliIdx (r + 1) a := by omega
        have hr : (cliffordGenPauliIdx (r + 1) a * 4 + 2) % 4 = 2 := by omega
        rw [hq, hr]
        unfold kron2
        rw [ih (by omega) a hlt (i / 2) (j / 2) hi' hj']
        rfl
      · by_cases heq1 : a = 2 * (r + 1) + 1
        · subst heq1
          rw [cliffordGen_step_eq1 r, cliffordGenPauliIdx_step_eq1 r]
          rw [pauliTensor]
          unfold kron2
          change matId (i / 2) (j / 2) * matX (i % 2) (j % 2) =
            pauliTensor (r + 1) 0 (i / 2) (j / 2) * pauli2 1 (i % 2) (j % 2)
          rw [pauliTensor_zero_eq_id]
          rfl
        · have heq2 : a = 2 * (r + 1) + 2 := by omega
          subst heq2
          rw [cliffordGen_step_eq2 r, cliffordGenPauliIdx_step_eq2 r]
          rw [pauliTensor]
          unfold kron2
          change matId (i / 2) (j / 2) * matJ (i % 2) (j % 2) =
            pauliTensor (r + 1) 0 (i / 2) (j / 2) * pauli2 3 (i % 2) (j % 2)
          rw [pauliTensor_zero_eq_id]
          rfl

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

/-! ### 6. Concrete Specializations (`Cl_3`, `Cl_5 ≅ Sp(4)`, `Cl_7 ≅ Spin(7)`) -/

/-- Exact intertwiner `C` for `m = 1` (`Cl_3`): `C = γ_2 = J`, `C^2 = -I_2`,
    `C γ_a C^{-1} = -γ_a^T`. -/
def intertwinerC1 : Mat := matJ

/-- Exact intertwiner `C` for `m = 2` (`Cl_5 ≅ Sp(4)`): `C = γ_2 γ_4 = J ⊗ (-X)`,
    `C^2 = -I_4`, `C^T = -C`. -/
def intertwinerC2 : Mat := kron2 matJ (matScale (-1) matX)

/-- Exact intertwiner `C` for `m = 3` (`Cl_7 ≅ Spin(7)`): `C = γ_2 γ_4 γ_6 = J ⊗ (-X) ⊗ J`,
    `C^2 = +I_8`. -/
def intertwinerC3 : Mat := kron2 (kron2 matJ (matScale (-1) matX)) matJ

/-- **Concrete `Cl_3` (`m = 1`) Generators Theorem**:
    exact anticommutation and split `(2, 1)` squares. -/
theorem cl3_generators_anticomm_and_sq :
    (∀ a, a < 3 → ∀ i j, i < 2 → j < 2 →
      matMul 2 (cliffordGen 1 a) (cliffordGen 1 a) i j = matScale (cliffordSign a) matId i j) ∧
    (∀ a b, a < 3 → b < 3 → a ≠ b → ∀ i j, i < 2 → j < 2 →
      matMul 2 (cliffordGen 1 a) (cliffordGen 1 b) i j +
        matMul 2 (cliffordGen 1 b) (cliffordGen 1 a) i j = 0) :=
  ⟨fun a ha i j hi hj => cliffordGen_sq 1 (by omega) a ha i j hi hj,
   fun a b ha hb hab i j hi hj => cliffordGen_anticomm 1 (by omega) a b ha hb hab i j hi hj⟩

/-- **Concrete `Cl_3` (`m = 1`) Intertwiner Theorem**:
    `C_1^2 = -I_2` and `C_1 γ_a (-C_1) = -γ_a^T`. -/
theorem cl3_intertwiner_C (a i j : Nat) (ha : a < 3) (hi : i < 2) (hj : j < 2) :
    matMul 2 intertwinerC1 intertwinerC1 i j = matScale (-1) matId i j ∧
    matMul 2 (matMul 2 intertwinerC1 (cliffordGen 1 a)) (matScale (-1) intertwinerC1) i j =
      matScale (-1) (matTrans (cliffordGen 1 a)) i j := by
  have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases ha3 with rfl | rfl | rfl <;>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide

/-- **Concrete `Cl_5 ≅ Sp(4)` (`m = 2`) Generators Theorem**:
    exact anticommutation and split `(3, 2)` squares. -/
theorem cl5_generators_anticomm_and_sq :
    (∀ a, a < 5 → ∀ i j, i < 4 → j < 4 →
      matMul 4 (cliffordGen 2 a) (cliffordGen 2 a) i j = matScale (cliffordSign a) matId i j) ∧
    (∀ a b, a < 5 → b < 5 → a ≠ b → ∀ i j, i < 4 → j < 4 →
      matMul 4 (cliffordGen 2 a) (cliffordGen 2 b) i j +
        matMul 4 (cliffordGen 2 b) (cliffordGen 2 a) i j = 0) :=
  ⟨fun a ha i j hi hj => cliffordGen_sq 2 (by omega) a ha i j hi hj,
   fun a b ha hb hab i j hi hj => cliffordGen_anticomm 2 (by omega) a b ha hb hab i j hi hj⟩

/-- **Concrete `Cl_5 ≅ Sp(4)` (`m = 2`) Exact Symplectic Intertwiner Theorem**:
    `C_2^2 = -I_4`, `C_2^T = -C_2`, and `C_2 γ_a (-C_2) = +γ_a^T` for all 5 generators! -/
theorem cl5_intertwiner_C (a i j : Nat) (ha : a < 5) (hi : i < 4) (hj : j < 4) :
    matMul 4 intertwinerC2 intertwinerC2 i j = matScale (-1) matId i j ∧
    matTrans intertwinerC2 i j = matScale (-1) intertwinerC2 i j ∧
    matMul 4 (matMul 4 intertwinerC2 (cliffordGen 2 a)) (matScale (-1) intertwinerC2) i j =
      matTrans (cliffordGen 2 a) i j := by
  have hi' : i / 2 < 2 := by omega
  have hj' : j / 2 < 2 := by omega
  have hri : i % 2 < 2 := Nat.mod_lt i (by omega)
  have hrj : j % 2 < 2 := Nat.mod_lt j (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold intertwinerC2
    have h4 : (4 : Nat) = 2 * 2 := rfl
    rw [h4, matMul_kron2]
    unfold kron2
    rw [matJ_sq (i / 2) (j / 2) hi' hj', matMul_scale_left, matMul_scale_right,
        matX_sq (i % 2) (j % 2) hri hrj]
    have hid := kron2_id i j
    unfold kron2 at hid
    unfold matScale
    rw [int_neg1_mul_neg1_triple, hid]
  · unfold intertwinerC2
    rw [kron2_trans]
    unfold kron2
    rw [matJ_trans (i / 2) (j / 2)]
    have hXT : matTrans (matScale (-1) matX) (i % 2) (j % 2) =
        matScale (-1) matX (i % 2) (j % 2) := by
      unfold matTrans matScale; rw [← matX_trans (i % 2) (j % 2)]; rfl
    rw [hXT]
    unfold matScale
    rw [Int.mul_assoc]
  · have ha5 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases ha5 with rfl | rfl | rfl | rfl | rfl <;>
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

/-- **Concrete `Cl_7 ≅ Spin(7)` (`m = 3`) Generators Theorem**:
    exact anticommutation and split `(4, 3)` squares. -/
theorem cl7_generators_anticomm_and_sq :
    (∀ a, a < 7 → ∀ i j, i < 8 → j < 8 →
      matMul 8 (cliffordGen 3 a) (cliffordGen 3 a) i j = matScale (cliffordSign a) matId i j) ∧
    (∀ a b, a < 7 → b < 7 → a ≠ b → ∀ i j, i < 8 → j < 8 →
      matMul 8 (cliffordGen 3 a) (cliffordGen 3 b) i j +
        matMul 8 (cliffordGen 3 b) (cliffordGen 3 a) i j = 0) :=
  ⟨fun a ha i j hi hj => cliffordGen_sq 3 (by omega) a ha i j hi hj,
   fun a b ha hb hab i j hi hj => cliffordGen_anticomm 3 (by omega) a b ha hb hab i j hi hj⟩

/-- **Concrete `Cl_7` (`m = 3`) Intertwiner Square & Symmetry Theorem**:
    `C_3^2 = +I_8` and `C_3^T = +C_3`. -/
theorem cl7_intertwiner_C3_sq_and_symm (i j : Nat) (hi : i < 8) (hj : j < 8) :
    matMul 8 intertwinerC3 intertwinerC3 i j = matId i j ∧
    matTrans intertwinerC3 i j = intertwinerC3 i j := by
  have hi4 : i / 2 < 4 := by omega
  have hj4 : j / 2 < 4 := by omega
  have hri : i % 2 < 2 := Nat.mod_lt i (by omega)
  have hrj : j % 2 < 2 := Nat.mod_lt j (by omega)
  have hc2 := cl5_intertwiner_C 0 (i / 2) (j / 2) (by omega) hi4 hj4
  constructor
  · unfold intertwinerC3
    have h8 : (8 : Nat) = 4 * 2 := rfl
    rw [h8, matMul_kron2]
    unfold kron2
    change matMul 4 intertwinerC2 intertwinerC2 (i / 2) (j / 2) *
      matMul 2 matJ matJ (i % 2) (j % 2) = matId i j
    rw [hc2.1, matJ_sq (i % 2) (j % 2) hri hrj]
    have hid := kron2_id i j
    unfold kron2 at hid
    unfold matScale
    rw [int_neg1_mul_neg1, hid]
  · unfold intertwinerC3
    rw [kron2_trans]
    unfold kron2
    change matTrans intertwinerC2 (i / 2) (j / 2) * matTrans matJ (i % 2) (j % 2) =
        intertwinerC2 (i / 2) (j / 2) * matJ (i % 2) (j % 2)
    rw [hc2.2.1, matJ_trans (i % 2) (j % 2)]
    unfold matScale
    rw [int_neg1_mul_neg1]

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

/-- **Concrete `Cl_3` (`m = 1`) Fierz Completeness Theorem**:
    `∑_{P ∈ Cl_3} P ⊗ P^{-1} = 2 · SWAP_2`. -/
theorem cl3_fierz_completeness (x y u v : Nat) (hx : x < 2) (hy : y < 2) (hu : u < 2) (hv : v < 2) :
    pauliFierzSum 1 x y u v = 2 * swapTensor x y u v :=
  pauli_fierz_completeness_all_m 1 x y u v hx hy hu hv

/-- **Concrete `Cl_5 ≅ Sp(4)` (`m = 2`) Fierz Completeness Theorem**:
    `∑_{P ∈ Cl_5} P ⊗ P^{-1} = 4 · SWAP_4`. -/
theorem cl5_fierz_completeness (x y u v : Nat) (hx : x < 4) (hy : y < 4) (hu : u < 4) (hv : v < 4) :
    pauliFierzSum 2 x y u v = 4 * swapTensor x y u v :=
  pauli_fierz_completeness_all_m 2 x y u v hx hy hu hv

/-- **Concrete `Cl_7 ≅ Spin(7)` (`m = 3`) Fierz Completeness Theorem**:
    `∑_{P ∈ Cl_7} P ⊗ P^{-1} = 8 · SWAP_8`. -/
theorem cl7_fierz_completeness (x y u v : Nat) (hx : x < 8) (hy : y < 8) (hu : u < 8) (hv : v < 8) :
    pauliFierzSum 3 x y u v = 8 * swapTensor x y u v :=
  pauli_fierz_completeness_all_m 3 x y u v hx hy hu hv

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
