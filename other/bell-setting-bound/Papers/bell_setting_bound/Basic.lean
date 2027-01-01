module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Portions adapted from Left to Solve (https://lefttosolve.com),
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "How Many Measurement Settings Can Quantum Nonlocality Require?",
Hexagon 2612.03323v1 (2026), https://hexagonmath.org/2612.03323v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/bell-setting-bound/tree/ab18fec137d1681a56a7152df98a306f79330061
Core statement definitions adapted from Left to Solve PR 218028 (Apache 2.0).
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Basic Definitions and Quantum Direct-Sum Closure

Core definitions aligned verbatim with the Left to Solve formal statement for
`sharp-quantum-bell-setting-bound` (`OMA.Physics.sharp_quantum_bell_setting_bound`):
- `settingBound X A = A ^ X - X * (A - 1)`,
- `Behavior X A Y B`, `IsDensityMatrix`, `IsPOVM`, `IsQuantum`, `IsLocalOn`,
- `IsNormalizedNS` (normalization and nonsignalling on a nonempty subset `S`),
- `settingBound_ge_two`,
- `isQuantum_convexComb` (explicit direct-sum quantum realization in dimensions
  `(dA₁ + dA₂, dB₁ + dB₂)`).
-/

namespace Papers.bell_setting_bound

@[expose] public section

namespace SharpBell

open scoped BigOperators ComplexOrder Matrix Kronecker

/-- The Zambrini Cruzeiro–Gisin setting bound `K(X, A) = A ^ X - X * (A - 1)`. -/
def settingBound (X A : ℕ) : ℕ :=
  A ^ X - X * (A - 1)

/-- A bipartite behavior `p(a, b | x, y)` indexed in the LTS signature order. -/
abbrev Behavior (X A Y B : ℕ) :=
  Fin A → Fin B → Fin X → Fin Y → ℝ

/-- A density matrix is a positive semidefinite complex matrix of trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A POVM on `ℂ^d` with `O` outcomes: positive semidefinite matrices summing to `1`. -/
def IsPOVM {d O : ℕ} (E : Fin O → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ o, (E o).PosSemidef) ∧ ∑ o : Fin O, E o = 1

/-- Finite-dimensional quantum realizability of a bipartite behavior. -/
def IsQuantum {X A Y B : ℕ} (p : Behavior X A Y B) : Prop :=
  ∃ (dA dB : ℕ), 0 < dA ∧ 0 < dB ∧
    ∃ (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
      (N : Fin Y → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
      IsDensityMatrix ρ ∧
      (∀ x, IsPOVM (M x)) ∧
      (∀ y, IsPOVM (N y)) ∧
      ∀ a b x y, (p a b x y : ℂ) = (ρ * (M x a ⊗ₖ N y b)).trace

/-- Local hidden-variable realizability on a subset `S` of Bob's settings. -/
def IsLocalOn {X A Y B : ℕ} (S : Finset (Fin Y)) (p : Behavior X A Y B) : Prop :=
  ∃ w : (Fin X → Fin A) → (S → Fin B) → ℝ,
    (∀ f g, 0 ≤ w f g) ∧
    (∑ f : Fin X → Fin A, ∑ g : S → Fin B, w f g = 1) ∧
    ∀ (a : Fin A) (b : Fin B) (x : Fin X) (y : S),
      p a b x y.val =
        ∑ f : Fin X → Fin A, ∑ g : S → Fin B,
          w f g * (if f x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)

/-- Deterministic behavior on `S` induced by response functions `f : Fin X → Fin A`
and `g : S → Fin B` (set to `0` outside `S`, used only at `y ∈ S`). -/
def detBehaviorOn {X A Y B : ℕ} (S : Finset (Fin Y))
    (f : Fin X → Fin A) (g : S → Fin B) : Behavior X A Y B :=
  fun a b x y =>
    if hy : y ∈ S then
      (if f x = a then (1 : ℝ) else 0) * (if g ⟨y, hy⟩ = b then (1 : ℝ) else 0)
    else 0

/-- Normalized nonsignalling conditions for a behavior on a subset `S` of Bob's settings. -/
structure IsNormalizedNS {X A Y B : ℕ} (S : Finset (Fin Y)) (p : Behavior X A Y B) : Prop where
  /-- Field `norm`. -/
  norm : ∀ x (y : S), ∑ a : Fin A, ∑ b : Fin B, p a b x y.val = 1
  /-- Field `nsA`. -/
  nsA : ∀ x a (y₁ y₂ : S), ∑ b : Fin B, p a b x y₁.val = ∑ b : Fin B, p a b x y₂.val
  /-- Field `nsB`. -/
  nsB : ∀ (y : S) b x₁ x₂, ∑ a : Fin A, p a b x₁ y.val = ∑ a : Fin A, p a b x₂ y.val

/-! ### Arithmetic bound `K(X, A) ≥ 2` -/

lemma mul_sub_one_add_two_le_pow {X A : ℕ} (hX : 2 ≤ X) (hA : 2 ≤ A) :
    X * (A - 1) + 2 ≤ A ^ X := by
  induction X, hX using Nat.le_induction with
  | base =>
    have h1 : 1 ≤ A := by omega
    have hsq : (A - 1) * (A - 1) + 2 * (A - 1) + 1 = A ^ 2 := by
      zify [h1]
      ring
    have hpos : 1 ≤ (A - 1) * (A - 1) := by
      have : 1 ≤ A - 1 := by omega
      nlinarith
    omega
  | succ k hk ih =>
    rw [pow_succ']
    have hstep1 : A * (k * (A - 1) + 2) ≤ A * A ^ k := Nat.mul_le_mul_left A ih
    have hstep2 : (k + 1) * (A - 1) + 2 ≤ A * (k * (A - 1) + 2) := by
      have hA2 : 2 ≤ A := hA
      have hmul : 2 * (k * (A - 1) + 2) ≤ A * (k * (A - 1) + 2) :=
        Nat.mul_le_mul_right _ hA2
      have hk1 : (k + 1) * (A - 1) + 2 ≤ 2 * (k * (A - 1) + 2) := by
        have : 2 * (A - 1) ≤ k * (A - 1) := Nat.mul_le_mul_right (A - 1) hk
        rw [add_mul, one_mul]
        omega
      exact le_trans hk1 hmul
    exact le_trans hstep2 hstep1

lemma settingBound_ge_two {X A : ℕ} (hX : 2 ≤ X) (hA : 2 ≤ A) :
    2 ≤ settingBound X A := by
  unfold settingBound
  have h := mul_sub_one_add_two_le_pow hX hA
  omega

lemma settingBound_add_eq {X A : ℕ} (hX : 2 ≤ X) (hA : 2 ≤ A) :
    settingBound X A + X * (A - 1) = A ^ X := by
  unfold settingBound
  have h := mul_sub_one_add_two_le_pow hX hA
  omega

/-! ### Positive semidefiniteness helpers -/

/-- A nonnegative real multiple of a rank-1 outer product `v vᴴ` is positive semidefinite. -/
lemma posSemidef_smul_vecMulVec {ι : Type*}
    {c : ℝ} (hc : 0 ≤ c) (v : ι → ℂ) :
    ((c : ℂ) • Matrix.vecMulVec v (star v)).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star v).smul (Complex.zero_le_real.mpr hc)

/-- A diagonal complex matrix with nonnegative real diagonal entries is positive semidefinite. -/
lemma posSemidef_diagonal_ofReal {ι : Type*} [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal fun i => (d i : ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact Complex.zero_le_real.mpr (hd i)

/-- Injection matrix associated to an embedding `e : ι₁ ↪ ι`. -/
def embedMatrix {ι₁ ι : Type*} [DecidableEq ι] (e : ι₁ ↪ ι) : Matrix ι₁ ι ℂ :=
  Matrix.of fun i₁ i => if i = e i₁ then 1 else 0

/-- Embed a square matrix `A` along an injection `e : ι₁ ↪ ι` via `Pᴴ * A * P`. -/
def embedSquare {ι₁ ι : Type*} [Fintype ι₁] [DecidableEq ι]
    (e : ι₁ ↪ ι) (A : Matrix ι₁ ι₁ ℂ) : Matrix ι ι ℂ :=
  (embedMatrix e)ᴴ * A * embedMatrix e

lemma posSemidef_embedSquare {ι₁ ι : Type*} [Fintype ι₁] [DecidableEq ι]
    (e : ι₁ ↪ ι) {A : Matrix ι₁ ι₁ ℂ} (hA : A.PosSemidef) :
    (embedSquare e A).PosSemidef :=
  hA.conjTranspose_mul_mul_same (embedMatrix e)

lemma embedSquare_apply {ι₁ ι : Type*} [Fintype ι₁] [DecidableEq ι]
    (e : ι₁ ↪ ι) (A : Matrix ι₁ ι₁ ℂ) (i j : ι) :
    embedSquare e A i j =
      ∑ a : ι₁, ∑ b : ι₁,
        (if i = e a then (1 : ℂ) else 0) * A a b * (if j = e b then (1 : ℂ) else 0) := by
  simp only [embedSquare, embedMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply]
  have hstar : ∀ a : ι₁, star (if i = e a then (1 : ℂ) else 0) = if i = e a then 1 else 0 := by
    intro a; split_ifs <;> simp
  simp_rw [hstar, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma embedSquare_apply_image {ι₁ ι : Type*} [Fintype ι₁] [DecidableEq ι]
    (e : ι₁ ↪ ι) (A : Matrix ι₁ ι₁ ℂ) (a b : ι₁) :
    embedSquare e A (e a) (e b) = A a b := by
  rw [embedSquare_apply, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hy
      have hne : e b ≠ e y := fun h => hy (e.injective h).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    have hne : e a ≠ e x := fun h => hx (e.injective h).symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma embedSquare_apply_of_not_mem_left {ι₁ ι : Type*} [Fintype ι₁] [DecidableEq ι]
    (e : ι₁ ↪ ι) (A : Matrix ι₁ ι₁ ℂ) {i j : ι} (hi : ∀ a, i ≠ e a) :
    embedSquare e A i j = 0 := by
  rw [embedSquare_apply]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  simp [hi a]

lemma embedSquare_apply_of_not_mem_right {ι₁ ι : Type*} [Fintype ι₁] [DecidableEq ι]
    (e : ι₁ ↪ ι) (A : Matrix ι₁ ι₁ ℂ) {i j : ι} (hj : ∀ b, j ≠ e b) :
    embedSquare e A i j = 0 := by
  rw [embedSquare_apply]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  simp [hj b]

lemma trace_embedSquare {ι₁ ι : Type*} [Fintype ι₁] [Fintype ι] [DecidableEq ι]
    (e : ι₁ ↪ ι) (A : Matrix ι₁ ι₁ ℂ) :
    (embedSquare e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, embedSquare_apply]
  calc
    ∑ i : ι, ∑ a : ι₁, ∑ b : ι₁,
        (if i = e a then (1 : ℂ) else 0) * A a b * (if i = e b then (1 : ℂ) else 0)
      = ∑ a : ι₁, ∑ b : ι₁, ∑ i : ι,
          (if i = e a then (1 : ℂ) else 0) * A a b * (if i = e b then (1 : ℂ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ a : ι₁, A a a := by
          classical
          refine Finset.sum_congr rfl fun a _ => ?_
          simp

lemma trace_embedSquare_mul {ι₁ ι : Type*} [Fintype ι₁] [Fintype ι] [DecidableEq ι]
    (e : ι₁ ↪ ι) (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι ι ℂ) :
    (embedSquare e A * B).trace = (A * B.submatrix e e).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply,
    embedSquare_apply]
  calc
    ∑ i : ι, ∑ k : ι,
        (∑ a : ι₁, ∑ b : ι₁,
          (if i = e a then (1 : ℂ) else 0) * A a b * (if k = e b then (1 : ℂ) else 0)) * B k i
      = ∑ i : ι, ∑ a : ι₁, ∑ k : ι, ∑ b : ι₁,
          (if i = e a then (1 : ℂ) else 0) * A a b * (if k = e b then (1 : ℂ) else 0) * B k i := by
          simp_rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : ι₁, ∑ i : ι, ∑ k : ι, ∑ b : ι₁,
          (if i = e a then (1 : ℂ) else 0) * A a b * (if k = e b then (1 : ℂ) else 0) * B k i :=
          Finset.sum_comm
    _ = ∑ a : ι₁, ∑ i : ι, ∑ b : ι₁, ∑ k : ι,
          (if i = e a then (1 : ℂ) else 0) * A a b * (if k = e b then (1 : ℂ) else 0) * B k i :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : ι₁, ∑ b : ι₁, ∑ i : ι, ∑ k : ι,
          (if i = e a then (1 : ℂ) else 0) * A a b * (if k = e b then (1 : ℂ) else 0) * B k i :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : ι₁, ∑ b : ι₁, A a b * B (e b) (e a) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single (e a)]
          · rw [Finset.sum_eq_single (e b)]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i _ hi
            refine Finset.sum_eq_zero fun k _ => ?_
            simp [hi]
          · intro h; exact absurd (Finset.mem_univ _) h

lemma embedSquare_sum {ι₁ ι α : Type*} [Fintype ι₁] [DecidableEq ι]
    (e : ι₁ ↪ ι) (s : Finset α) (f : α → Matrix ι₁ ι₁ ℂ) :
    ∑ a ∈ s, embedSquare e (f a) = embedSquare e (∑ a ∈ s, f a) := by
  simp only [embedSquare]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]

lemma kronecker_sum_left {l m n p α : Type*} (s : Finset α)
    (f : α → Matrix l m ℂ) (B : Matrix n p ℂ) :
    (∑ a ∈ s, f a) ⊗ₖ B = ∑ a ∈ s, (f a ⊗ₖ B) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

lemma kronecker_sum_right {l m n p α : Type*} (s : Finset α)
    (A : Matrix l m ℂ) (f : α → Matrix n p ℂ) :
    A ⊗ₖ (∑ b ∈ s, f b) = ∑ b ∈ s, (A ⊗ₖ f b) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-! ### Normalization & nonsignalling of quantum and local behaviors -/

lemma isNormalizedNS_of_isQuantum {X A Y B : ℕ} {S : Finset (Fin Y)} {p : Behavior X A Y B}
    (hp : IsQuantum p) : IsNormalizedNS S p := by
  rcases hp with ⟨dA, dB, _, _, ρ, M, N, ⟨_, htr⟩, hM, hN, hborn⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    apply Complex.ofReal_injective
    push_cast
    simp_rw [hborn]
    have hsum : (∑ a : Fin A, ∑ b : Fin B, (ρ * (M x a ⊗ₖ N y.val b)).trace) =
        (ρ * ((∑ a : Fin A, M x a) ⊗ₖ (∑ b : Fin B, N y.val b))).trace := by
      simp_rw [← Matrix.trace_sum, ← Finset.mul_sum, ← kronecker_sum_right, ← kronecker_sum_left]
    rw [hsum, (hM x).2, (hN y.val).2, Matrix.one_kronecker_one, mul_one, htr]
  · intro x a y₁ y₂
    apply Complex.ofReal_injective
    push_cast
    simp_rw [hborn, ← Matrix.trace_sum, ← Finset.mul_sum, ← kronecker_sum_right,
      (hN y₁.val).2, (hN y₂.val).2]
  · intro y b x₁ x₂
    apply Complex.ofReal_injective
    push_cast
    simp_rw [hborn, ← Matrix.trace_sum, ← Finset.mul_sum, ← kronecker_sum_left,
      (hM x₁).2, (hM x₂).2]

lemma isNormalizedNS_of_isLocalOn {X A Y B : ℕ} {S : Finset (Fin Y)} {p : Behavior X A Y B}
    (hp : IsLocalOn S p) : IsNormalizedNS S p := by
  rcases hp with ⟨w, _, hwsum, hpeq⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp_rw [hpeq]
    calc
      ∑ a : Fin A, ∑ b : Fin B, ∑ f : Fin X → Fin A, ∑ g : S → Fin B,
          w f g * (if f x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)
        = ∑ a : Fin A, ∑ f : Fin X → Fin A, ∑ g : S → Fin B, ∑ b : Fin B,
            w f g * (if f x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ f : Fin X → Fin A, ∑ g : S → Fin B, ∑ a : Fin A, ∑ b : Fin B,
            w f g * (if f x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ f : Fin X → Fin A, ∑ g : S → Fin B, w f g *
            (∑ a : Fin A, if f x = a then (1 : ℝ) else 0) *
            (∑ b : Fin B, if g y = b then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = ∑ f : Fin X → Fin A, ∑ g : S → Fin B, w f g := by
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
          simp
      _ = 1 := hwsum
  · intro x a y₁ y₂
    simp_rw [hpeq]
    have hside : ∀ y : S,
        (∑ b : Fin B, ∑ f : Fin X → Fin A, ∑ g : S → Fin B,
          w f g * (if f x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)) =
        ∑ f : Fin X → Fin A, ∑ g : S → Fin B, w f g * (if f x = a then (1 : ℝ) else 0) := by
      intro y
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.mul_sum]
      simp
    rw [hside y₁, hside y₂]
  · intro y b x₁ x₂
    simp_rw [hpeq]
    have hside : ∀ x : Fin X,
        (∑ a : Fin A, ∑ f : Fin X → Fin A, ∑ g : S → Fin B,
          w f g * (if f x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)) =
        ∑ f : Fin X → Fin A, ∑ g : S → Fin B, w f g * (if g y = b then (1 : ℝ) else 0) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      have : ∀ a : Fin A,
          w f g * (if f x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0) =
          (w f g * (if g y = b then (1 : ℝ) else 0)) * (if f x = a then (1 : ℝ) else 0) := by
        intro a; ring
      simp_rw [this, ← Finset.mul_sum]
      simp
    rw [hside x₁, hside x₂]

/-! ### Direct-sum convex mixture of finite-dimensional quantum behaviors -/

/-- Direct-sum convex combination of two finite-dimensional quantum behaviors in
dimensions `(dA₁ + dA₂, dB₁ + dB₂)`. -/
lemma isQuantum_convexComb {X A Y B : ℕ} {p₁ p₂ : Behavior X A Y B}
    (hp₁ : IsQuantum p₁) (hp₂ : IsQuantum p₂) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsQuantum (fun a b x y => (1 - lam) * p₁ a b x y + lam * p₂ a b x y) := by
  rcases hp₁ with ⟨dA₁, dB₁, hdA₁, hdB₁, ρ₁, M₁, N₁, ⟨hρ₁_psd, hρ₁_tr⟩, hM₁, hN₁, hborn₁⟩
  rcases hp₂ with ⟨dA₂, dB₂, hdA₂, hdB₂, ρ₂, M₂, N₂, ⟨hρ₂_psd, hρ₂_tr⟩, hM₂, hN₂, hborn₂⟩
  refine ⟨dA₁ + dA₂, dB₁ + dB₂, by omega, by omega, ?_⟩
  let eA₁ : Fin dA₁ ↪ Fin (dA₁ + dA₂) :=
    ⟨fun i => finSumFinEquiv (Sum.inl i), fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩
  let eA₂ : Fin dA₂ ↪ Fin (dA₁ + dA₂) :=
    ⟨fun i => finSumFinEquiv (Sum.inr i), fun _ _ h => Sum.inr.inj (finSumFinEquiv.injective h)⟩
  let eB₁ : Fin dB₁ ↪ Fin (dB₁ + dB₂) :=
    ⟨fun j => finSumFinEquiv (Sum.inl j), fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩
  let eB₂ : Fin dB₂ ↪ Fin (dB₁ + dB₂) :=
    ⟨fun j => finSumFinEquiv (Sum.inr j), fun _ _ h => Sum.inr.inj (finSumFinEquiv.injective h)⟩
  let eAB₁ : Fin dA₁ × Fin dB₁ ↪ Fin (dA₁ + dA₂) × Fin (dB₁ + dB₂) := eA₁.prodMap eB₁
  let eAB₂ : Fin dA₂ × Fin dB₂ ↪ Fin (dA₁ + dA₂) × Fin (dB₁ + dB₂) := eA₂.prodMap eB₂
  let ρ : Matrix (Fin (dA₁ + dA₂) × Fin (dB₁ + dB₂)) (Fin (dA₁ + dA₂) × Fin (dB₁ + dB₂)) ℂ :=
    ((1 - lam : ℝ) : ℂ) • embedSquare eAB₁ ρ₁ + ((lam : ℝ) : ℂ) • embedSquare eAB₂ ρ₂
  let M : Fin X → Fin A → Matrix (Fin (dA₁ + dA₂)) (Fin (dA₁ + dA₂)) ℂ :=
    fun x a => embedSquare eA₁ (M₁ x a) + embedSquare eA₂ (M₂ x a)
  let N : Fin Y → Fin B → Matrix (Fin (dB₁ + dB₂)) (Fin (dB₁ + dB₂)) ℂ :=
    fun y b => embedSquare eB₁ (N₁ y b) + embedSquare eB₂ (N₂ y b)
  refine ⟨ρ, M, N, ?_, ?_, ?_, ?_⟩
  · -- IsDensityMatrix ρ
    refine ⟨?_, ?_⟩
    · exact ((posSemidef_embedSquare eAB₁ hρ₁_psd).smul
        (Complex.zero_le_real.mpr (by linarith))).add
        ((posSemidef_embedSquare eAB₂ hρ₂_psd).smul
        (Complex.zero_le_real.mpr h0))
    · simp only [ρ, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        trace_embedSquare, hρ₁_tr, hρ₂_tr, mul_one]
      push_cast
      ring
  · -- ∀ x, IsPOVM (M x)
    intro x
    refine ⟨fun a => (posSemidef_embedSquare eA₁ ((hM₁ x).1 a)).add
        (posSemidef_embedSquare eA₂ ((hM₂ x).1 a)), ?_⟩
    have hsum : ∑ a : Fin A, M x a =
        embedSquare eA₁ (∑ a : Fin A, M₁ x a) + embedSquare eA₂ (∑ a : Fin A, M₂ x a) := by
      simp only [M, Finset.sum_add_distrib, embedSquare_sum]
    rw [hsum, (hM₁ x).2, (hM₂ x).2]
    ext i j
    rcases finSumFinEquiv.surjective i with ⟨i₁ | i₂, rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨j₁ | j₂, rfl⟩
    · have hne1 : ∀ a, eA₁ i₁ ≠ eA₂ a := by
        intro a h; cases finSumFinEquiv.injective h
      simp only [Matrix.add_apply, Matrix.one_apply]
      change embedSquare eA₁ 1 (eA₁ i₁) (eA₁ j₁) + embedSquare eA₂ 1 (eA₁ i₁) (eA₁ j₁) =
        if eA₁ i₁ = eA₁ j₁ then 1 else 0
      rw [embedSquare_apply_image, embedSquare_apply_of_not_mem_left eA₂ _ hne1, add_zero]
      simp [eA₁.injective.eq_iff, Matrix.one_apply]
    · have hne1 : ∀ b, finSumFinEquiv (Sum.inr j₂) ≠ eA₁ b := by
        intro b h; cases finSumFinEquiv.injective h
      have hne2 : ∀ a, finSumFinEquiv (Sum.inl i₁) ≠ eA₂ a := by
        intro a h; cases finSumFinEquiv.injective h
      simp only [Matrix.add_apply, Matrix.one_apply]
      rw [embedSquare_apply_of_not_mem_right eA₁ _ hne1,
          embedSquare_apply_of_not_mem_left eA₂ _ hne2, add_zero]
      have hne : finSumFinEquiv (Sum.inl i₁) ≠ finSumFinEquiv (Sum.inr j₂) := by
        intro h; cases finSumFinEquiv.injective h
      rw [ite_eq_right hne]
    · have hne1 : ∀ a, finSumFinEquiv (Sum.inr i₂) ≠ eA₁ a := by
        intro a h; cases finSumFinEquiv.injective h
      have hne2 : ∀ b, finSumFinEquiv (Sum.inl j₁) ≠ eA₂ b := by
        intro b h; cases finSumFinEquiv.injective h
      simp only [Matrix.add_apply, Matrix.one_apply]
      rw [embedSquare_apply_of_not_mem_left eA₁ _ hne1,
          embedSquare_apply_of_not_mem_right eA₂ _ hne2, add_zero]
      have hne : finSumFinEquiv (Sum.inr i₂) ≠ finSumFinEquiv (Sum.inl j₁) := by
        intro h; cases finSumFinEquiv.injective h
      rw [ite_eq_right hne]
    · have hne1 : ∀ a, eA₂ i₂ ≠ eA₁ a := by
        intro a h; cases finSumFinEquiv.injective h
      simp only [Matrix.add_apply, Matrix.one_apply]
      change embedSquare eA₁ 1 (eA₂ i₂) (eA₂ j₂) + embedSquare eA₂ 1 (eA₂ i₂) (eA₂ j₂) =
        if eA₂ i₂ = eA₂ j₂ then 1 else 0
      rw [embedSquare_apply_of_not_mem_left eA₁ _ hne1, zero_add, embedSquare_apply_image]
      simp [eA₂.injective.eq_iff, Matrix.one_apply]
  · -- ∀ y, IsPOVM (N y)
    intro y
    refine ⟨fun b => (posSemidef_embedSquare eB₁ ((hN₁ y).1 b)).add
        (posSemidef_embedSquare eB₂ ((hN₂ y).1 b)), ?_⟩
    have hsum : ∑ b : Fin B, N y b =
        embedSquare eB₁ (∑ b : Fin B, N₁ y b) + embedSquare eB₂ (∑ b : Fin B, N₂ y b) := by
      simp only [N, Finset.sum_add_distrib, embedSquare_sum]
    rw [hsum, (hN₁ y).2, (hN₂ y).2]
    ext i j
    rcases finSumFinEquiv.surjective i with ⟨i₁ | i₂, rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨j₁ | j₂, rfl⟩
    · have hne2 : ∀ a, eB₁ i₁ ≠ eB₂ a := by
        intro a h; cases finSumFinEquiv.injective h
      simp only [Matrix.add_apply, Matrix.one_apply]
      change embedSquare eB₁ 1 (eB₁ i₁) (eB₁ j₁) + embedSquare eB₂ 1 (eB₁ i₁) (eB₁ j₁) =
        if eB₁ i₁ = eB₁ j₁ then 1 else 0
      rw [embedSquare_apply_image, embedSquare_apply_of_not_mem_left eB₂ _ hne2, add_zero]
      simp [eB₁.injective.eq_iff, Matrix.one_apply]
    · have hne1 : ∀ b, finSumFinEquiv (Sum.inr j₂) ≠ eB₁ b := by
        intro b h; cases finSumFinEquiv.injective h
      have hne2 : ∀ a, finSumFinEquiv (Sum.inl i₁) ≠ eB₂ a := by
        intro a h; cases finSumFinEquiv.injective h
      simp only [Matrix.add_apply, Matrix.one_apply]
      rw [embedSquare_apply_of_not_mem_right eB₁ _ hne1,
          embedSquare_apply_of_not_mem_left eB₂ _ hne2, add_zero]
      have hne : finSumFinEquiv (Sum.inl i₁) ≠ finSumFinEquiv (Sum.inr j₂) := by
        intro h; cases finSumFinEquiv.injective h
      rw [ite_eq_right hne]
    · have hne1 : ∀ a, finSumFinEquiv (Sum.inr i₂) ≠ eB₁ a := by
        intro a h; cases finSumFinEquiv.injective h
      have hne2 : ∀ b, finSumFinEquiv (Sum.inl j₁) ≠ eB₂ b := by
        intro b h; cases finSumFinEquiv.injective h
      simp only [Matrix.add_apply, Matrix.one_apply]
      rw [embedSquare_apply_of_not_mem_left eB₁ _ hne1,
          embedSquare_apply_of_not_mem_right eB₂ _ hne2, add_zero]
      have hne : finSumFinEquiv (Sum.inr i₂) ≠ finSumFinEquiv (Sum.inl j₁) := by
        intro h; cases finSumFinEquiv.injective h
      rw [ite_eq_right hne]
    · have hne1 : ∀ a, eB₂ i₂ ≠ eB₁ a := by
        intro a h; cases finSumFinEquiv.injective h
      simp only [Matrix.add_apply, Matrix.one_apply]
      change embedSquare eB₁ 1 (eB₂ i₂) (eB₂ j₂) + embedSquare eB₂ 1 (eB₂ i₂) (eB₂ j₂) =
        if eB₂ i₂ = eB₂ j₂ then 1 else 0
      rw [embedSquare_apply_of_not_mem_left eB₁ _ hne1, zero_add, embedSquare_apply_image]
      simp [eB₂.injective.eq_iff, Matrix.one_apply]
  · -- Born rule reproduction
    intro a b x y
    have hsub1 : (M x a ⊗ₖ N y b).submatrix eAB₁ eAB₁ = M₁ x a ⊗ₖ N₁ y b := by
      ext ⟨i₁, j₁⟩ ⟨i₁', j₁'⟩
      have hA_zero : ∀ u, eA₁ i₁ ≠ eA₂ u := by
        intro u h; cases finSumFinEquiv.injective h
      have hB_zero : ∀ v, eB₁ j₁ ≠ eB₂ v := by
        intro v h; cases finSumFinEquiv.injective h
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, M, N,
        Matrix.add_apply, eAB₁, Function.Embedding.coe_prodMap, Prod.map_apply]
      rw [embedSquare_apply_image, embedSquare_apply_of_not_mem_left eA₂ _ hA_zero, add_zero,
          embedSquare_apply_image, embedSquare_apply_of_not_mem_left eB₂ _ hB_zero, add_zero]
    have hsub2 : (M x a ⊗ₖ N y b).submatrix eAB₂ eAB₂ = M₂ x a ⊗ₖ N₂ y b := by
      ext ⟨i₂, j₂⟩ ⟨i₂', j₂'⟩
      have hA_zero : ∀ u, eA₂ i₂ ≠ eA₁ u := by
        intro u h; cases finSumFinEquiv.injective h
      have hB_zero : ∀ v, eB₂ j₂ ≠ eB₁ v := by
        intro v h; cases finSumFinEquiv.injective h
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, M, N,
        Matrix.add_apply, eAB₂, Function.Embedding.coe_prodMap, Prod.map_apply]
      rw [embedSquare_apply_of_not_mem_left eA₁ _ hA_zero, zero_add, embedSquare_apply_image,
          embedSquare_apply_of_not_mem_left eB₁ _ hB_zero, zero_add, embedSquare_apply_image]
    simp only [ρ, add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      trace_embedSquare_mul, hsub1, hsub2, ← hborn₁, ← hborn₂]
    push_cast
    ring

end SharpBell

end

end Papers.bell_setting_bound
