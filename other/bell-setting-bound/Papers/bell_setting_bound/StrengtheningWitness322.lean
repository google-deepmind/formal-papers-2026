module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "How Many Measurement Settings Can Quantum Nonlocality Require?",
Hexagon 2612.03323v1 (2026), https://hexagonmath.org/2612.03323v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/bell-setting-bound/tree/ab18fec137d1681a56a7152df98a306f79330061
-/

public import Papers.bell_setting_bound.Main
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# StrengtheningWitness322

Part of the Lean 4 formalization of `other/bell-setting-bound` (Hexagon `2612.03323v1`).
-/

namespace Papers.bell_setting_bound

@[expose] public section

namespace SharpBell

open scoped BigOperators ComplexOrder Matrix Kronecker

/-! ### Section 1: Universal `d = 1` Locality No-Go (`d_min ≥ 2`) -/

/-- A behavior is realized in local Hilbert-space dimensions `(dA, dB)`. -/
def IsQuantumDim {X A Y B : ℕ} (dA dB : ℕ) (p : Behavior X A Y B) : Prop :=
  0 < dA ∧ 0 < dB ∧
    ∃ (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
      (N : Fin Y → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
      IsDensityMatrix ρ ∧
      (∀ x, IsPOVM (M x)) ∧
      (∀ y, IsPOVM (N y)) ∧
      ∀ a b x y, (p a b x y : ℂ) = (ρ * (M x a ⊗ₖ N y b)).trace

lemma isQuantum_of_isQuantumDim {X A Y B dA dB : ℕ} {p : Behavior X A Y B}
    (h : IsQuantumDim dA dB p) : IsQuantum p :=
  ⟨dA, dB, h⟩

/-- Every `1 × 1` positive semidefinite complex matrix has a nonnegative real scalar entry. -/
lemma posSemidef_fin_one_entry {M : Matrix (Fin 1) (Fin 1) ℂ} (hM : M.PosSemidef) :
    0 ≤ (M 0 0).re ∧ (M 0 0).im = 0 := by
  have hdot := hM.dotProduct_mulVec_nonneg (fun _ : Fin 1 => (1 : ℂ))
  have hval : (star (fun _ : Fin 1 => (1 : ℂ))) ⬝ᵥ (M *ᵥ (fun _ : Fin 1 => (1 : ℂ))) = M 0 0 := by
    simp [dotProduct, Matrix.mulVec]
  rw [hval, Complex.nonneg_iff] at hdot
  exact ⟨hdot.1, hdot.2.symm⟩

/-- **Universal `d = 1` Locality Theorem:** Every quantum behavior in local dimensions
`d_A = d_B = 1` factorizes and is local on every subset `S`. -/
theorem isLocalOn_of_dim_one {X A Y B : ℕ} {p : Behavior X A Y B}
    (hp : IsQuantumDim 1 1 p) (S : Finset (Fin Y)) :
    IsLocalOn S p := by
  rcases hp with ⟨_, _, ρ, M, N, ⟨_, hρ_tr⟩, hM, hN, hborn⟩
  have hρ00 : ρ (0, 0) (0, 0) = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_one] using hρ_tr
  let pA : Fin X → Fin A → ℝ := fun x a => (M x a 0 0).re
  let pB : Fin Y → Fin B → ℝ := fun y b => (N y b 0 0).re
  have hpA_nn : ∀ x a, 0 ≤ pA x a := fun x a => (posSemidef_fin_one_entry ((hM x).1 a)).1
  have hpB_nn : ∀ y b, 0 ≤ pB y b := fun y b => (posSemidef_fin_one_entry ((hN y).1 b)).1
  have hM_eq : ∀ x a, M x a 0 0 = (pA x a : ℂ) := fun x a => by
    apply Complex.ext
    · rfl
    · simp [(posSemidef_fin_one_entry ((hM x).1 a)).2]
  have hN_eq : ∀ y b, N y b 0 0 = (pB y b : ℂ) := fun y b => by
    apply Complex.ext
    · rfl
    · simp [(posSemidef_fin_one_entry ((hN y).1 b)).2]
  have hpA_sum : ∀ x, ∑ a : Fin A, pA x a = 1 := fun x => by
    have h1 := congrArg (fun T : Matrix (Fin 1) (Fin 1) ℂ => (T 0 0).re) (hM x).2
    simpa [pA, Matrix.sum_apply, Complex.re_sum] using h1
  have hpB_sum : ∀ y, ∑ b : Fin B, pB y b = 1 := fun y => by
    have h1 := congrArg (fun T : Matrix (Fin 1) (Fin 1) ℂ => (T 0 0).re) (hN y).2
    simpa [pB, Matrix.sum_apply, Complex.re_sum] using h1
  have hp_prod : ∀ a b x y, p a b x y = pA x a * pB y b := fun a b x y => by
    apply Complex.ofReal_injective
    rw [hborn a b x y]
    have htr : (ρ * (M x a ⊗ₖ N y b)).trace = ρ (0, 0) (0, 0) * (M x a 0 0 * N y b 0 0) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply]
    rw [htr, hρ00, one_mul, hM_eq x a, hN_eq y b, Complex.ofReal_mul]
  let w : (Fin X → Fin A) → (S → Fin B) → ℝ := fun α β =>
    (∏ x : Fin X, pA x (α x)) * (∏ y : S, pB y.val (β y))
  refine ⟨w, ?_, ?_, ?_⟩
  · intro α β
    exact mul_nonneg (Finset.prod_nonneg fun x _ => hpA_nn x (α x))
      (Finset.prod_nonneg fun y _ => hpB_nn y.val (β y))
  · have hA : ∑ α : Fin X → Fin A, ∏ x : Fin X, pA x (α x) = 1 := by
      rw [← Fintype.prod_sum pA]
      exact Finset.prod_eq_one fun x _ => hpA_sum x
    have hB : ∑ β : S → Fin B, ∏ y : S, pB y.val (β y) = 1 := by
      rw [← Fintype.prod_sum (fun (y : S) (b : Fin B) => pB y.val b)]
      exact Finset.prod_eq_one fun y _ => hpB_sum y.val
    simp only [w, ← Finset.mul_sum, hB, mul_one, hA]
  · intro a b x y
    rw [hp_prod a b x y.val]
    have hfactor :
        (∑ α : Fin X → Fin A, ∑ β : S → Fin B,
          w α β * (if α x = a then (1 : ℝ) else 0) * (if β y = b then (1 : ℝ) else 0)) =
        (∑ α : Fin X → Fin A, (∏ x' : Fin X, pA x' (α x')) * (if α x = a then (1 : ℝ) else 0)) *
        (∑ β : S → Fin B, (∏ y' : S, pB y'.val (β y')) * (if β y = b then (1 : ℝ) else 0)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by dsimp only [w]; ring
    rw [hfactor]
    have hA_marg :
        (∑ α : Fin X → Fin A, (∏ x' : Fin X, pA x' (α x')) * (if α x = a then (1 : ℝ) else 0)) =
        pA x a := by
      have hrew : ∀ α : Fin X → Fin A,
          (∏ x' : Fin X, pA x' (α x')) * (if α x = a then (1 : ℝ) else 0) =
          ∏ x' : Fin X, if x' = x then pA x' (α x') * (if α x' = a then (1 : ℝ) else 0)
                        else pA x' (α x') := by
        intro α
        rw [← Finset.mul_prod_erase Finset.univ
              (fun x' : Fin X => if x' = x then pA x' (α x') * (if α x' = a then (1 : ℝ) else 0)
                                 else pA x' (α x')) (Finset.mem_univ x),
            ← Finset.mul_prod_erase Finset.univ (fun x' : Fin X => pA x' (α x')) (Finset.mem_univ
              x)]
        simp only [↓reduceIte]
        have hrest :
            (∏ x' ∈ Finset.univ.erase x,
              if x' = x then pA x' (α x') * (if α x' = a then (1 : ℝ) else 0) else pA x' (α x')) =
            ∏ x' ∈ Finset.univ.erase x, pA x' (α x') :=
          Finset.prod_congr rfl fun x' hx' => ite_eq_right (Finset.ne_of_mem_erase hx')
        rw [hrest]; ring
      simp_rw [hrew]
      rw [← Fintype.prod_sum (fun (x' : Fin X) (a' : Fin A) =>
        if x' = x then pA x' a' * (if a' = a then (1 : ℝ) else 0) else pA x' a'),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
      have hrest : (∏ x' ∈ Finset.univ.erase x,
          ∑ a' : Fin A, if x' = x then pA x' a' *
            (if a' = a then (1 : ℝ) else 0) else pA x' a') = 1 :=
        Finset.prod_eq_one fun x' hx' => by simp [Finset.ne_of_mem_erase hx', hpA_sum x']
      rw [hrest, mul_one]; simp
    have hB_marg :
        (∑ β : S → Fin B, (∏ y' : S, pB y'.val (β y')) * (if β y = b then (1 : ℝ) else 0)) =
        pB y.val b := by
      have hrew : ∀ β : S → Fin B,
          (∏ y' : S, pB y'.val (β y')) * (if β y = b then (1 : ℝ) else 0) =
          ∏ y' : S, if y' = y then pB y'.val (β y') * (if β y' = b then (1 : ℝ) else 0)
                    else pB y'.val (β y') := by
        intro β
        rw [← Finset.mul_prod_erase Finset.univ
              (fun y' : S => if y' = y then pB y'.val (β y') * (if β y' = b then (1 : ℝ) else 0)
                             else pB y'.val (β y')) (Finset.mem_univ y),
            ← Finset.mul_prod_erase Finset.univ (fun y' : S => pB y'.val (β y'))
              (Finset.mem_univ y)]
        simp only [↓reduceIte]
        have hrest :
            (∏ y' ∈ Finset.univ.erase y,
              if y' = y then pB y'.val (β y') *
                (if β y' = b then (1 : ℝ) else 0) else pB y'.val (β y')) =
            ∏ y' ∈ Finset.univ.erase y, pB y'.val (β y') :=
          Finset.prod_congr rfl fun y' hy' => ite_eq_right (Finset.ne_of_mem_erase hy')
        rw [hrest]; ring
      simp_rw [hrew]
      rw [← Fintype.prod_sum (fun (y' : S) (b' : Fin B) =>
        if y' = y then pB y'.val b' * (if b' = b then (1 : ℝ) else 0) else pB y'.val b'),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ y)]
      have hrest : (∏ y' ∈ Finset.univ.erase y,
          ∑ b' : Fin B, if y' = y then pB y'.val b' *
            (if b' = b then (1 : ℝ) else 0) else pB y'.val b') = 1 :=
        Finset.prod_eq_one fun y' hy' => by simp [Finset.ne_of_mem_erase hy', hpB_sum y'.val]
      rw [hrest, mul_one]; simp
    rw [hA_marg, hB_marg]

/-- Any nonlocal behavior realized in equal local dimensions `d_A = d_B = d` satisfies `2 ≤ d`. -/
theorem two_le_dim_of_nonlocal {X A Y B d : ℕ} {p : Behavior X A Y B}
    (hp : IsQuantumDim d d p) (hnl : ¬ IsLocalOn Finset.univ p) : 2 ≤ d := by
  have hd : 0 < d := hp.1
  by_contra hlt
  have hd1 : d = 1 := by omega
  subst hd1
  exact hnl (isLocalOn_of_dim_one hp Finset.univ)

/-! ### Section 2: Rank-1 Projector Eigenvector Commutant Criterion -/

/-- If `T` commutes with a nonzero rank-1 outer product `c • (v vᴴ)` (where `c ≠ 0` and
`∑ k, star (v k) * v k ≠ 0`), then `v` is an eigenvector of `T`. -/
lemma exists_eigval_of_comm_rank1 {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    {c : ℂ} (hc : c ≠ 0) {v : Fin n → ℂ} (hv : (∑ k : Fin n, star (v k) * v k) ≠ 0)
    (hcomm : T * (c • Matrix.vecMulVec v (star v)) = (c • Matrix.vecMulVec v (star v)) * T) :
    ∃ μ : ℂ, T *ᵥ v = μ • v := by
  let r : ℂ := ∑ k : Fin n, star (v k) * v k
  let μ : ℂ := r⁻¹ * ∑ k : Fin n, star (v k) * (T *ᵥ v) k
  refine ⟨μ, ?_⟩
  ext i
  have hmv := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M *ᵥ v) i) hcomm
  have hlhs : ((T * (c • Matrix.vecMulVec v (star v))) *ᵥ v) i = c * r * (T *ᵥ v) i := by
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    have hP : (Matrix.vecMulVec v (star v) *ᵥ v) = r • v := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
        Pi.smul_apply, smul_eq_mul, r]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hP, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hrhs : (((c • Matrix.vecMulVec v (star v)) * T) *ᵥ v) i = c * (r * μ) * v i := by
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply, Pi.star_apply, μ]
    have hfactor : (∑ x : Fin n, v i * star (v x) * ∑ x_1 : Fin n, T x x_1 * v x_1) =
        v i * ∑ x : Fin n, star (v x) * ∑ x_1 : Fin n, T x x_1 * v x_1 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hfactor, ← mul_assoc r r⁻¹, mul_inv_cancel₀ hv, one_mul]
    ring
  rw [hlhs, hrhs] at hmv
  have hcr : c * r ≠ 0 := mul_ne_zero hc hv
  have hsub : (c * r) * ((T *ᵥ v) i - μ * v i) = 0 := by
    calc
      (c * r) * ((T *ᵥ v) i - μ * v i)
        = c * r * (T *ᵥ v) i - c * (r * μ) * v i := by ring
      _ = 0 := by rw [hmv, sub_self]
  rcases mul_eq_zero.mp hsub with h0 | h0
  · exact absurd h0 hcr
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact sub_eq_zero.mp h0

/-- **Generic Irreducibility Criterion (`T = μ • 1`):**
If `B : Matrix (Fin n) (Fin n) ℂ` has two-sided inverse `Binv`, every column of `B` is an
eigenvector of `T`, and `w` is an eigenvector of `T` whose expansion `Binv *ᵥ w` has all
entries nonzero, then `T` is a scalar multiple of the identity (`T = μ • 1`). -/
theorem eq_smul_one_of_eigenvector_basis {n : ℕ} {T B Binv : Matrix (Fin n) (Fin n) ℂ}
    (hL : Binv * B = 1) (hR : B * Binv = 1)
    {lam : Fin n → ℂ} (hB : ∀ j : Fin n, T *ᵥ (fun i => B i j) = lam j • (fun i => B i j))
    {w : Fin n → ℂ} {μ : ℂ} (hw : T *ᵥ w = μ • w)
    (hnz : ∀ j : Fin n, (Binv *ᵥ w) j ≠ 0) :
    T = μ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hTB : T * B = B * Matrix.diagonal lam := by
    ext i j
    have hj := congrFun (hB j) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hj
    rw [Matrix.mul_diagonal, Matrix.mul_apply, hj, mul_comm]
  let c : Fin n → ℂ := Binv *ᵥ w
  have hBc : B *ᵥ c = w := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  have heq_vec : (Matrix.diagonal lam) *ᵥ c = μ • c := by
    have h1 : B *ᵥ ((Matrix.diagonal lam) *ᵥ c) = B *ᵥ (μ • c) := by
      rw [Matrix.mulVec_mulVec, ← hTB, ← Matrix.mulVec_mulVec, hBc, hw, Matrix.mulVec_smul, hBc]
    have h2 := congrArg (Binv *ᵥ ·) h1
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hL, Matrix.one_mul,
      Matrix.one_mulVec] at h2
    exact h2
  have hlam_eq : ∀ j : Fin n, lam j = μ := fun j => by
    have hj := congrFun heq_vec j
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hj
    have hsub : (lam j - μ) * c j = 0 := by rw [sub_mul, hj, sub_self]
    rcases mul_eq_zero.mp hsub with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 (hnz j)
  have hdiag : Matrix.diagonal lam = μ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hlam_eq i]
    · simp [hij]
  rw [hdiag, Matrix.mul_smul, Matrix.mul_one] at hTB
  calc
    T = T * 1 := (Matrix.mul_one T).symm
    _ = T * (B * Binv) := by rw [hR]
    _ = (T * B) * Binv := (Matrix.mul_assoc T B Binv).symm
    _ = (μ • B) * Binv := by rw [hTB]
    _ = μ • (B * Binv) := Matrix.smul_mul μ B Binv
    _ = μ • 1 := by rw [hR]

/-! ### Section 3: Exact-ℚ Pythagorean Two-Qubit Witness for `(3, 2, 2)` (`d_min(3, 2, 2) = 2`) -/

section Witness322

instance instNeZeroSettingBound32 : NeZero (settingBound 3 2) := ⟨by decide⟩

/-- Pythagorean amplitudes `ct = -220/509`, `st = -459/509` (`220^2 + 459^2 = 509^2`). -/
noncomputable def ct322 : ℝ := -(220 : ℝ) / 509
/-- Auxiliary definition `st322` in `StrengtheningWitness322`. -/
noncomputable def st322 : ℝ := -(459 : ℝ) / 509

lemma pythagorean_322 : ct322 ^ 2 + st322 ^ 2 = 1 := by
  unfold ct322 st322; norm_num

/-- Pure two-qubit state vector `|Ψ⟩ = (-220/509)|00⟩ + (-459/509)|11⟩` on `Fin 2 × Fin 2`. -/
noncomputable def psi322 : Fin 2 × Fin 2 → ℂ := fun p =>
  if p.1 = 0 ∧ p.2 = 0 then (ct322 : ℂ)
  else if p.1 = 1 ∧ p.2 = 1 then (st322 : ℂ)
  else 0

/-- Pure two-qubit density matrix `ρ_322 = |Ψ⟩⟨Ψ|`. -/
noncomputable def rho322 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec psi322 (star psi322)

lemma isDensityMatrix_rho322 : IsDensityMatrix rho322 := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star psi322, ?_⟩
  simp only [rho322, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, psi322, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide, and_self, and_false, false_and, ↓reduceIte,
    zero_mul, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_add]
  have h1 : ct322 * ct322 + st322 * st322 = 1 := by
    have := pythagorean_322; linarith [sq ct322, sq st322]
  rw [h1, Complex.ofReal_one]

lemma isPure_rho322 : rho322 * rho322 = rho322 := by
  ext p q
  simp only [rho322, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have hnorm : (∑ r : Fin 2 × Fin 2, star (psi322 r) * psi322 r) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, psi322, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, and_self, and_false, false_and, ↓reduceIte,
      mul_zero, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have h1 : ct322 * ct322 + st322 * st322 = 1 := by
      have := pythagorean_322; linarith [sq ct322, sq st322]
    rw [h1, Complex.ofReal_one]
  have hrew : (∑ r : Fin 2 × Fin 2, psi322 p * star (psi322 r) * (psi322 r * star (psi322 q))) =
      psi322 p * (∑ r : Fin 2 × Fin 2, star (psi322 r) * psi322 r) * star (psi322 q) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hrew, hnorm, mul_one]

/-- Full Schmidt rank `2` of `psi322`: both diagonal Schmidt coefficients are nonzero. -/
lemma fullSchmidtRank_psi322 : ct322 ≠ 0 ∧ st322 ≠ 0 := by
  unfold ct322 st322; constructor <;> norm_num

/-- Stereographic rank-1 complex eigenvectors `v₀, v₁ ∈ ℂ^2` for Bloch vector `±n_sign(u, w)`. -/
def stereoVec0 (sign : Bool) (u w : ℝ) : Fin 2 → ℂ :=
  if sign then ![(1 : ℂ), ⟨u, w⟩] else ![⟨u, -w⟩, (1 : ℂ)]

/-- Auxiliary definition `stereoVec1` in `StrengtheningWitness322`. -/
def stereoVec1 (sign : Bool) (u w : ℝ) : Fin 2 → ℂ :=
  if sign then ![⟨-u, w⟩, (1 : ℂ)] else ![(-1 : ℂ), ⟨u, w⟩]

/-- Exact rational stereographic rank-1 projective binary POVM on `ℂ^2`. -/
noncomputable def stereoPOVM (sign : Bool) (u w : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℝ := (1 + u ^ 2 + w ^ 2)⁻¹
  ![((c : ℝ) : ℂ) • Matrix.vecMulVec (stereoVec0 sign u w) (star (stereoVec0 sign u w)),
    ((c : ℝ) : ℂ) • Matrix.vecMulVec (stereoVec1 sign u w) (star (stereoVec1 sign u w))]

lemma stereo_den_pos (u w : ℝ) : 0 < 1 + u ^ 2 + w ^ 2 := by
  have hu : 0 ≤ u ^ 2 := sq_nonneg u
  have hw : 0 ≤ w ^ 2 := sq_nonneg w
  linarith

lemma stereoVec0_norm_sq (sign : Bool) (u w : ℝ) :
    ∑ i : Fin 2, star (stereoVec0 sign u w i) * stereoVec0 sign u w i =
      ((1 + u ^ 2 + w ^ 2 : ℝ) : ℂ) := by
  rw [Fin.sum_univ_two]
  cases sign <;>
    simp only [stereoVec0, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one,
      Complex.star_def] <;>
    apply Complex.ext <;>
    (simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im]; ring)

lemma stereoVec1_norm_sq (sign : Bool) (u w : ℝ) :
    ∑ i : Fin 2, star (stereoVec1 sign u w i) * stereoVec1 sign u w i =
      ((1 + u ^ 2 + w ^ 2 : ℝ) : ℂ) := by
  rw [Fin.sum_univ_two]
  cases sign <;>
    simp only [stereoVec1, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one,
      Complex.star_def] <;>
    apply Complex.ext <;>
    (simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im]; ring)

lemma isPOVM_stereoPOVM (sign : Bool) (u w : ℝ) : IsPOVM (stereoPOVM sign u w) := by
  have hden_pos : 0 < 1 + u ^ 2 + w ^ 2 := stereo_den_pos u w
  have hc_nn : 0 ≤ (1 + u ^ 2 + w ^ 2)⁻¹ := inv_nonneg.mpr (le_of_lt hden_pos)
  have hinv : (1 + u ^ 2 + w ^ 2)⁻¹ * (1 + u ^ 2 + w ^ 2) = 1 :=
    inv_mul_cancel₀ (ne_of_gt hden_pos)
  refine ⟨Fin.forall_fin_two.mpr
    ⟨posSemidef_smul_vecMulVec hc_nn _, posSemidef_smul_vecMulVec hc_nn _⟩, ?_⟩
  rw [Fin.sum_univ_two]
  ext i j
  cases sign <;> revert i j <;>
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_,
      ?_⟩⟩ <;>
    (simp only [stereoPOVM, stereoVec0, stereoVec1, Bool.false_eq_true, ↓reduceIte,
        Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        smul_eq_mul, Complex.star_def]
     apply Complex.ext <;>
       simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
         Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
         Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
         Complex.neg_re, Complex.neg_im])
  all_goals first
    | ring1
    | (calc _ = (1 + u ^ 2 + w ^ 2)⁻¹ * (1 + u ^ 2 + w ^ 2) := by ring
            _ = 1 := hinv)

lemma isProj_stereoPOVM (sign : Bool) (u w : ℝ) (o : Fin 2) :
    stereoPOVM sign u w o * stereoPOVM sign u w o = stereoPOVM sign u w o := by
  have hden_ne : ((1 + u ^ 2 + w ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (stereo_den_pos u w))
  have hgen : ∀ v : Fin 2 → ℂ, (∑ k : Fin 2, star (v k) * v k) = ((1 + u ^ 2 + w ^ 2 : ℝ) : ℂ) →
      let P : Matrix (Fin 2) (Fin 2) ℂ :=
        (((1 + u ^ 2 + w ^ 2)⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec v (star v)
      P * P = P := by
    intro v hnorm P
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, Complex.ofReal_inv]
    have hrew :
        (∑ k : Fin 2,
          ((1 + u ^ 2 + w ^ 2 : ℝ) : ℂ)⁻¹ * (v i * star (v k)) *
            (((1 + u ^ 2 + w ^ 2 : ℝ) : ℂ)⁻¹ * (v k * star (v j)))) =
        ((1 + u ^ 2 + w ^ 2 : ℝ) : ℂ)⁻¹ * (v i * star (v j)) *
          (((1 + u ^ 2 + w ^ 2 : ℝ) : ℂ)⁻¹ * ∑ k : Fin 2, star (v k) * v k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hrew, hnorm, inv_mul_cancel₀ hden_ne, mul_one]
  revert o
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · exact hgen (stereoVec0 sign u w) (stereoVec0_norm_sq sign u w)
  · exact hgen (stereoVec1 sign u w) (stereoVec1_norm_sq sign u w)

lemma isHermitian_stereoPOVM (sign : Bool) (u w : ℝ) (o : Fin 2) :
    (stereoPOVM sign u w o).IsHermitian :=
  ((isPOVM_stereoPOVM sign u w).1 o).isHermitian

/-- Exact Born-rule trace formula for `rho322` with any two rank-1 scaled projectors
`(cA • vA vAᴴ) ⊗ (cB • vB vBᴴ)`. -/
lemma trace_rho322_rank1 (cA cB : ℝ) (vA vB : Fin 2 → ℂ) :
    (rho322 *
      ((((cA : ℝ) : ℂ) • Matrix.vecMulVec vA (star vA)) ⊗ₖ
       (((cB : ℝ) : ℂ) • Matrix.vecMulVec vB (star vB)))).trace =
    ((cA * cB * (((ct322 : ℂ) * vA 0 * vB 0 + (st322 : ℂ) * vA 1 * vB 1).re ^ 2 +
                 ((ct322 : ℂ) * vA 0 * vB 0 + (st322 : ℂ) * vA 1 * vB 1).im ^ 2) : ℝ) : ℂ) := by
  let z : ℂ := (ct322 : ℂ) * vA 0 * vB 0 + (st322 : ℂ) * vA 1 * vB 1
  have hzz : z * star z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;>
      (simp only [Complex.star_def, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring)
  have htr : (rho322 *
      ((((cA : ℝ) : ℂ) • Matrix.vecMulVec vA (star vA)) ⊗ₖ
       (((cB : ℝ) : ℂ) • Matrix.vecMulVec vB (star vB)))).trace =
      ((cA : ℝ) : ℂ) * ((cB : ℝ) : ℂ) * (z * star z) := by
    simp only [rho322, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, Pi.star_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, psi322, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, and_self, and_false, false_and, ↓reduceIte,
      map_zero, mul_zero, zero_mul, add_zero, zero_add, z, star_add, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    ring
  rw [htr, hzz]
  push_cast
  ring

/-- Concrete stereographic parameters for `(3, 2, 2)` (Theorem 18(1), the paper). -/
noncomputable def alice322 : Fin 3 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![stereoPOVM true (5 / 19) (3 / 14),
    stereoPOVM true (-1 / 20) (6 / 13),
    stereoPOVM true (6 / 11) (9 / 17)]

/-- The all-ones uncovered string `(1, 1, 1)` for `(X, A) = (3, 2)`. -/
def oneUncovered32 : UncoveredSing 3 2 le_rfl le_rfl :=
  ⟨fun _ => 1, fun i hi => by
    -- Pick the third coordinate `j ∉ {i, predFin i}`
    have hp0 : predFin le_rfl (0 : Fin 3) = 2 := Fin.ext (predFin_val_zero le_rfl)
    have hp1 : predFin le_rfl (1 : Fin 3) = 0 := Fin.ext (predFin_val_pos le_rfl (i :=
      1) (by decide))
    have hp2 : predFin le_rfl (2 : Fin 3) = 1 := Fin.ext (predFin_val_pos le_rfl (i :=
      2) (by decide))
    have hthird : ∃ j : Fin 3, j ≠ i ∧ j ≠ predFin le_rfl i := by
      rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h | h | h
      · have hi0 : i = 0 := Fin.ext h; subst hi0; exact ⟨1, by decide, by rw [hp0]; decide⟩
      · have hi1 : i = 1 := Fin.ext h; subst hi1; exact ⟨2, by decide, by rw [hp1]; decide⟩
      · have hi2 : i = 2 := Fin.ext h; subst hi2; exact ⟨0, by decide, by rw [hp2]; decide⟩
    rcases hthird with ⟨j, hji, hjp⟩
    have h0 := hi.2 j hji hjp
    exact absurd (congrArg Fin.val h0) (by simp)⟩

lemma uncovered32_eq_zero_or_one (u : UncoveredSing 3 2 le_rfl le_rfl) :
    u = zeroUncovered le_rfl le_rfl ∨ u = oneUncovered32 := by
  have hp0 : predFin le_rfl (0 : Fin 3) = 2 := Fin.ext (predFin_val_zero le_rfl)
  have hp1 : predFin le_rfl (1 : Fin 3) = 0 := Fin.ext (predFin_val_pos le_rfl (i := 1) (by decide))
  have hp2 : predFin le_rfl (2 : Fin 3) = 1 := Fin.ext (predFin_val_pos le_rfl (i := 2) (by decide))
  have hval : ∀ x : Fin 3, u.val x = 0 ∨ u.val x = 1 := fun x => by
    have hlt := (u.val x).isLt
    by_cases h0 : (u.val x).val = 0
    · left; exact Fin.ext h0
    · right; exact Fin.ext (show (u.val x).val = 1 by omega)
  rcases hval 0 with h0 | h0 <;> rcases hval 1 with h1 | h1 <;> rcases hval 2 with h2 | h2
  · left; apply Subtype.ext; funext x; fin_cases x <;> assumption
  · exfalso; apply u.property 0
    refine ⟨by rw [hp0]; exact h2, fun j hj0 hjp => ?_⟩
    fin_cases j
    · exact absurd rfl hj0
    · exact h1
    · exact absurd hp0.symm hjp
  · exfalso; apply u.property 2
    refine ⟨by rw [hp2]; exact h1, fun j hj2 hjp => ?_⟩
    fin_cases j
    · exact h0
    · exact absurd hp2.symm hjp
    · exact absurd rfl hj2
  · exfalso; apply u.property 2
    refine ⟨by rw [hp2]; exact h1, fun j hj2 hjp => ?_⟩
    fin_cases j
    · exact h0
    · exact absurd hp2.symm hjp
    · exact absurd rfl hj2
  · exfalso; apply u.property 1
    refine ⟨by rw [hp1]; exact h0, fun j hj1 hjp => ?_⟩
    fin_cases j
    · exact absurd hp1.symm hjp
    · exact absurd rfl hj1
    · exact h2
  · exfalso; apply u.property 0
    refine ⟨by rw [hp0]; exact h2, fun j hj0 hjp => ?_⟩
    fin_cases j
    · exact absurd rfl hj0
    · exact h1
    · exact absurd hp0.symm hjp
  · exfalso; apply u.property 1
    refine ⟨by rw [hp1]; exact h0, fun j hj1 hjp => ?_⟩
    fin_cases j
    · exact absurd hp1.symm hjp
    · exact absurd rfl hj1
    · exact h2
  · right; apply Subtype.ext; funext x; fin_cases x <;> assumption

/-- Auxiliary definition `bob322` in `StrengtheningWitness322`. -/
noncomputable def bob322 : Fin (settingBound 3 2) → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun y =>
  match (equivMulti (X := 3) (A := 2) le_rfl le_rfl).symm y with
  | Sum.inl i =>
      if i.val = 0 then stereoPOVM true (7 / 4) (-3 / 19)
      else if i.val = 1 then stereoPOVM true (-2 / 15) (3 / 14)
      else stereoPOVM true (-4 / 11) (-18 / 19)
  | Sum.inr u =>
      if u.val = (zeroUncovered (X := 3) (A := 2) le_rfl le_rfl).val then
        stereoPOVM false (-1 / 6) (1 / 15)
      else stereoPOVM true (4 / 7) (-3 / 5)

/-- Auxiliary definition `p322` in `StrengtheningWitness322`. -/
noncomputable def p322 : Behavior 3 2 (settingBound 3 2) 2 := fun a b x y =>
  ((rho322 * (alice322 x a ⊗ₖ bob322 y b)).trace).re

/-- Exact rational Born probability helper for two stereographic POVM elements on `rho322`. -/
noncomputable def born322Stereo (sA : Bool) (uA wA : ℝ) (a : Fin 2) (sB : Bool) (uB wB : ℝ) (b :
  Fin 2) : ℝ :=
  let vA := if a = 0 then stereoVec0 sA uA wA else stereoVec1 sA uA wA
  let vB := if b = 0 then stereoVec0 sB uB wB else stereoVec1 sB uB wB
  let z : ℂ := (ct322 : ℂ) * vA 0 * vB 0 + (st322 : ℂ) * vA 1 * vB 1
  (1 + uA ^ 2 + wA ^ 2)⁻¹ * (1 + uB ^ 2 + wB ^ 2)⁻¹ * (z.re ^ 2 + z.im ^ 2)

lemma trace_rho322_stereo (sA : Bool) (uA wA : ℝ) (a : Fin 2)
    (sB : Bool) (uB wB : ℝ) (b : Fin 2) :
    (rho322 * (stereoPOVM sA uA wA a ⊗ₖ stereoPOVM sB uB wB b)).trace =
      (born322Stereo sA uA wA a sB uB wB b : ℂ) := by
  revert a b
  refine Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
  · simp only [stereoPOVM, born322Stereo, Matrix.cons_val_zero, Matrix.cons_val_one,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    exact trace_rho322_rank1 _ _ _ _

/-- **Theorem 18(1) — Quantum realizability in dimension `d = 2`:** `p322` is realized on
`ℂ^2 ⊗ ℂ^2` by the pure Pythagorean state `rho322` and projective measurements `alice322`,
  `bob322`. -/
theorem isQuantumDim_p322 : IsQuantumDim 2 2 p322 := by
  refine ⟨by omega, by omega, rho322, alice322, bob322, isDensityMatrix_rho322, ?_, ?_, ?_⟩
  · intro x; fin_cases x
    · exact isPOVM_stereoPOVM true (5 / 19) (3 / 14)
    · exact isPOVM_stereoPOVM true (-1 / 20) (6 / 13)
    · exact isPOVM_stereoPOVM true (6 / 11) (9 / 17)
  · intro y; unfold bob322
    cases (equivMulti (X := 3) (A := 2) le_rfl le_rfl).symm y with
    | inl i => dsimp only; split_ifs <;> exact isPOVM_stereoPOVM _ _ _
    | inr u => dsimp only; split_ifs <;> exact isPOVM_stereoPOVM _ _ _
  · intro a b x y
    have htr : ∃ r : ℝ, (rho322 * (alice322 x a ⊗ₖ bob322 y b)).trace = (r : ℂ) := by
      have hA : ∃ sA uA wA, alice322 x = stereoPOVM sA uA wA := by
        fin_cases x
        · exact ⟨true, 5 / 19, 3 / 14, rfl⟩
        · exact ⟨true, -1 / 20, 6 / 13, rfl⟩
        · exact ⟨true, 6 / 11, 9 / 17, rfl⟩
      have hB : ∃ sB uB wB, bob322 y = stereoPOVM sB uB wB := by
        unfold bob322
        cases (equivMulti (X := 3) (A := 2) le_rfl le_rfl).symm y with
        | inl i =>
          dsimp only; split_ifs
          · exact ⟨true, 7 / 4, -3 / 19, rfl⟩
          · exact ⟨true, -2 / 15, 3 / 14, rfl⟩
          · exact ⟨true, -4 / 11, -18 / 19, rfl⟩
        | inr u =>
          dsimp only; split_ifs
          · exact ⟨false, -1 / 6, 1 / 15, rfl⟩
          · exact ⟨true, 4 / 7, -3 / 5, rfl⟩
      rcases hA with ⟨sA, uA, wA, hAeq⟩
      rcases hB with ⟨sB, uB, wB, hBeq⟩
      refine ⟨born322Stereo sA uA wA a sB uB wB b, ?_⟩
      rw [hAeq, hBeq]
      exact trace_rho322_stereo sA uA wA a sB uB wB b
    rcases htr with ⟨r, hr⟩
    simp [p322, hr]

/-- Exact ZCG Bell evaluation formula on any normalized nonsignalling behavior for `(3, 2, 2)`. -/
lemma evalBell_322_cell_formula (p : Behavior 3 2 (settingBound 3 2) 2)
    (hp : IsNormalizedNS Finset.univ p) :
    let e := equivMulti (X := 3) (A := 2) le_rfl le_rfl
    let pB1 : SettingMulti 3 2 le_rfl le_rfl → ℝ := fun s =>
      p 0 1 0 (e s) + p 1 1 0 (e s)
    evalBell (facetFamilyMulti 3 2 le_rfl le_rfl) p =
      1
      + (pB1 (Sum.inl 0) - p 0 1 1 (e (Sum.inl 0)) - p 1 1 2 (e (Sum.inl 0)))
      + (pB1 (Sum.inl 1) - p 1 1 0 (e (Sum.inl 1)) - p 0 1 2 (e (Sum.inl 1)))
      + (pB1 (Sum.inl 2) - p 0 1 0 (e (Sum.inl 2)) - p 1 1 1 (e (Sum.inl 2)))
      + (2 * pB1 (Sum.inr (zeroUncovered le_rfl le_rfl))
         - p 0 1 0 (e (Sum.inr (zeroUncovered le_rfl le_rfl)))
         - p 0 1 1 (e (Sum.inr (zeroUncovered le_rfl le_rfl)))
         - p 0 1 2 (e (Sum.inr (zeroUncovered le_rfl le_rfl))))
      + (2 * pB1 (Sum.inr oneUncovered32)
         - p 1 1 0 (e (Sum.inr oneUncovered32))
         - p 1 1 1 (e (Sum.inr oneUncovered32))
         - p 1 1 2 (e (Sum.inr oneUncovered32))) := by
  intro e pB1
  have hpos2 : ∀ (f : PosFin 2 → ℝ), ∑ b : PosFin 2, f b = f ⟨1, by decide⟩ := fun f => by
    let b1 : PosFin 2 := ⟨1, by decide⟩
    rw [Finset.sum_eq_single b1]
    · intro b _ hb
      exfalso; apply hb; apply Subtype.ext
      have hlt := b.val.isLt; have hne : b.val.val ≠ 0 := fun hv => b.property (Fin.ext hv)
      exact Fin.ext (show b.val.val = 1 by omega)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpB_ns : ∀ (s : SettingMulti 3 2 le_rfl le_rfl) (x : Fin 3),
      p 0 1 x (e s) + p 1 1 x (e s) = pB1 s := fun s x => by
    have hns := hp.nsB ⟨e s, Finset.mem_univ _⟩ 1 x 0
    simpa only [Fin.sum_univ_two, pB1] using hns
  unfold evalBell
  have hgx0 : (∑ x : Fin 3, ∑ a : PosFin 2, (facetFamilyMulti 3 2 le_rfl le_rfl).gx x a.val *
      ∑ b : Fin 2, p a.val b x 0) = 0 := by simp [facetFamilyMulti]
  rw [show (facetFamilyMulti 3 2 le_rfl le_rfl).g₀ = 1 from rfl, hgx0, add_zero]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))), add_assoc,
      ← Finset.sum_add_distrib, ← Equiv.sum_comp e, Fintype.sum_sum_type, Fin.sum_univ_three]
  -- Split `UncoveredSing 3 2` into `{zeroUncovered, oneUncovered32}`
  have hne01 : zeroUncovered (X := 3) (A := 2) le_rfl le_rfl ≠ oneUncovered32 := fun h => by
    have hv := congrArg (fun u : UncoveredSing 3 2 le_rfl le_rfl => (u.val 0).val) h
    simp [zeroUncovered, oneUncovered32] at hv
  have hsing_sum : ∀ φ : UncoveredSing 3 2 le_rfl le_rfl → ℝ,
      (∑ u : UncoveredSing 3 2 le_rfl le_rfl, φ u) =
      φ (zeroUncovered le_rfl le_rfl) + φ oneUncovered32 := fun φ => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (zeroUncovered le_rfl le_rfl))]
    congr 1
    rw [Finset.sum_eq_single oneUncovered32]
    · intro u hu hne1
      exfalso
      rcases uncovered32_eq_zero_or_one u with rfl | rfl
      · exact (Finset.ne_of_mem_erase hu) rfl
      · exact hne1 rfl
    · intro h; exfalso; exact h (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ _⟩)
  rw [hsing_sum]
  -- Evaluate each of the 5 cell terms directly!
  have hcell_eval : ∀ s : SettingMulti 3 2 le_rfl le_rfl,
      (facetFamilyMulti 3 2 le_rfl le_rfl).c (e s) *
        (∑ a : Fin 2, ∑ b : PosFin 2, p a b.val 0 (e s)) +
      (∑ x : Fin 3, ∑ a : PosFin 2, ∑ b : PosFin 2,
        (facetFamilyMulti 3 2 le_rfl le_rfl).u (e s) x a.val * p a.val b.val x (e s)) =
      cMultiRaw le_rfl le_rfl s * pB1 s +
        uMultiRaw le_rfl le_rfl s 0 1 * p 1 1 0 (e s) +
        uMultiRaw le_rfl le_rfl s 1 1 * p 1 1 1 (e s) +
        uMultiRaw le_rfl le_rfl s 2 1 * p 1 1 2 (e s) := by
    intro s
    simp only [facetFamilyMulti, e, Equiv.symm_apply_apply]
    simp_rw [hpos2]
    rw [Fin.sum_univ_two, Fin.sum_univ_three]
    dsimp only [pB1]; ring
  simp_rw [hcell_eval]
  -- Compute `cMultiRaw` and `uMultiRaw` for all 5 explicit cells
  have hp0 : predFin le_rfl (0 : Fin 3) = 2 := Fin.ext (predFin_val_zero le_rfl)
  have hp1 : predFin le_rfl (1 : Fin 3) = 0 := Fin.ext (predFin_val_pos le_rfl (i := 1) (by decide))
  have hp2 : predFin le_rfl (2 : Fin 3) = 1 := Fin.ext (predFin_val_pos le_rfl (i := 2) (by decide))
  have hL0 : cMultiRaw le_rfl le_rfl (Sum.inl (0 : Fin 3)) = 0 ∧
      uMultiRaw le_rfl le_rfl (Sum.inl (0 : Fin 3)) 0 1 = 0 ∧
      uMultiRaw le_rfl le_rfl (Sum.inl (0 : Fin 3)) 1 1 = 1 ∧
      uMultiRaw le_rfl le_rfl (Sum.inl (0 : Fin 3)) 2 1 = -1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [cMultiRaw, fixedCoords, cellVal, hp0]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by decide,
        Finset.mem_univ (1 : Fin 3)⟩),
          Finset.sum_eq_single (2 : Fin 3)]
      · simp
      · intro j hj hne
        exfalso
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
        fin_cases j
        · exact hj0 rfl
        · exact hj1 rfl
        · exact hne rfl
      · intro h; exfalso; exact h (Finset.mem_erase.mpr ⟨by decide,
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩⟩)
    · simp [uMultiRaw, fixedCoords]
    · simp [uMultiRaw, fixedCoords, cellVal, hp0]
    · simp [uMultiRaw, fixedCoords, cellVal, hp0]
  have hL1 : cMultiRaw le_rfl le_rfl (Sum.inl (1 : Fin 3)) = 0 ∧
      uMultiRaw le_rfl le_rfl (Sum.inl (1 : Fin 3)) 0 1 = -1 ∧
      uMultiRaw le_rfl le_rfl (Sum.inl (1 : Fin 3)) 1 1 = 0 ∧
      uMultiRaw le_rfl le_rfl (Sum.inl (1 : Fin 3)) 2 1 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [cMultiRaw, fixedCoords, cellVal, hp1]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by decide,
        Finset.mem_univ (0 : Fin 3)⟩),
          Finset.sum_eq_single (2 : Fin 3)]
      · simp
      · intro j hj hne
        exfalso
        have hj1 : j ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        fin_cases j
        · exact hj0 rfl
        · exact hj1 rfl
        · exact hne rfl
      · intro h; exfalso; exact h (Finset.mem_erase.mpr ⟨by decide,
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩⟩)
    · simp [uMultiRaw, fixedCoords, cellVal, hp1]
    · simp [uMultiRaw, fixedCoords]
    · simp [uMultiRaw, fixedCoords, cellVal, hp1]
  have hL2 : cMultiRaw le_rfl le_rfl (Sum.inl (2 : Fin 3)) = 0 ∧
      uMultiRaw le_rfl le_rfl (Sum.inl (2 : Fin 3)) 0 1 = 1 ∧
      uMultiRaw le_rfl le_rfl (Sum.inl (2 : Fin 3)) 1 1 = -1 ∧
      uMultiRaw le_rfl le_rfl (Sum.inl (2 : Fin 3)) 2 1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [cMultiRaw, fixedCoords, cellVal, hp2]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by decide,
        Finset.mem_univ (0 : Fin 3)⟩),
          Finset.sum_eq_single (1 : Fin 3)]
      · simp
      · intro j hj hne
        exfalso
        have hj2 : j ≠ 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        fin_cases j
        · exact hj0 rfl
        · exact hne rfl
        · exact hj2 rfl
      · intro h; exfalso; exact h (Finset.mem_erase.mpr ⟨by decide,
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩⟩)
    · simp [uMultiRaw, fixedCoords, cellVal, hp2]
    · simp [uMultiRaw, fixedCoords, cellVal, hp2]
    · simp [uMultiRaw, fixedCoords]
  have hC0 : cMultiRaw le_rfl le_rfl (Sum.inr (zeroUncovered le_rfl le_rfl)) = -1 ∧
      uMultiRaw le_rfl le_rfl (Sum.inr (zeroUncovered le_rfl le_rfl)) 0 1 = 1 ∧
      uMultiRaw le_rfl le_rfl (Sum.inr (zeroUncovered le_rfl le_rfl)) 1 1 = 1 ∧
      uMultiRaw le_rfl le_rfl (Sum.inr (zeroUncovered le_rfl le_rfl)) 2 1 = 1 := by
    refine ⟨by simp [cMultiRaw, fixedCoords, cellVal, zeroUncovered],
      by simp [uMultiRaw, fixedCoords, cellVal, zeroUncovered],
      by simp [uMultiRaw, fixedCoords, cellVal, zeroUncovered],
      by simp [uMultiRaw, fixedCoords, cellVal, zeroUncovered]⟩
  have hC1 : cMultiRaw le_rfl le_rfl (Sum.inr oneUncovered32) = 2 ∧
      uMultiRaw le_rfl le_rfl (Sum.inr oneUncovered32) 0 1 = -1 ∧
      uMultiRaw le_rfl le_rfl (Sum.inr oneUncovered32) 1 1 = -1 ∧
      uMultiRaw le_rfl le_rfl (Sum.inr oneUncovered32) 2 1 = -1 := by
    refine ⟨?_, by simp [uMultiRaw, fixedCoords, cellVal, oneUncovered32],
      by simp [uMultiRaw, fixedCoords, cellVal, oneUncovered32],
      by simp [uMultiRaw, fixedCoords, cellVal, oneUncovered32]⟩
    simp only [cMultiRaw, fixedCoords, cellVal, oneUncovered32, Fin.sum_univ_three]
    norm_num
  rw [hL0.1, hL0.2.1, hL0.2.2.1, hL0.2.2.2,
      hL1.1, hL1.2.1, hL1.2.2.1, hL1.2.2.2,
      hL2.1, hL2.2.1, hL2.2.2.1, hL2.2.2.2,
      hC0.1, hC0.2.1, hC0.2.2.1, hC0.2.2.2,
      hC1.1, hC1.2.1, hC1.2.2.1, hC1.2.2.2]
  have hn01 := hpB_ns (Sum.inl 0) 1
  have hn12 := hpB_ns (Sum.inl 1) 2
  have hn20 := hpB_ns (Sum.inl 2) 0
  have hnC00 := hpB_ns (Sum.inr (zeroUncovered le_rfl le_rfl)) 0
  have hnC01 := hpB_ns (Sum.inr (zeroUncovered le_rfl le_rfl)) 1
  have hnC02 := hpB_ns (Sum.inr (zeroUncovered le_rfl le_rfl)) 2
  linarith

private noncomputable abbrev e322 := equivMulti (X := 3) (A := 2) le_rfl le_rfl

private lemma p322_eq_born322Stereo (a b : Fin 2) {x : Fin 3} {s : SettingMulti 3 2 le_rfl le_rfl}
    {sA : Bool} {uA wA : ℝ} {sB : Bool} {uB wB : ℝ}
    (hA : alice322 x = stereoPOVM sA uA wA)
    (hB : bob322 (e322 s) = stereoPOVM sB uB wB) :
    p322 a b x (e322 s) = born322Stereo sA uA wA a sB uB wB b := by
  simp only [p322, hA, hB, trace_rho322_stereo, Complex.ofReal_re]

private lemma p322_cell_L0 :
    (p322 0 1 0 (e322 (Sum.inl 0)) + p322 1 1 0 (e322 (Sum.inl 0)) -
      p322 0 1 1 (e322 (Sum.inl 0)) - p322 1 1 2 (e322 (Sum.inl 0))) =
    -(1620166750383772768 : ℝ) / 13865183873282479787 := by
  have hB0 : bob322 (e322 (Sum.inl 0)) = stereoPOVM true (7 / 4) (-3 / 19) := by simp [bob322, e322]
  rw [p322_eq_born322Stereo 0 1 (show alice322 0 = stereoPOVM true (5 / 19) (3 / 14) from rfl) hB0,
      p322_eq_born322Stereo 1 1 (show alice322 0 = stereoPOVM true (5 / 19) (3 / 14) from rfl) hB0,
      p322_eq_born322Stereo 0 1 (show alice322 1 = stereoPOVM true (-1 / 20) (6 / 13) from rfl) hB0,
      p322_eq_born322Stereo 1 1 (show alice322 2 = stereoPOVM true (6 / 11) (9 / 17) from rfl) hB0]
  simp only [born322Stereo, stereoVec0, stereoVec1, ct322, st322,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  norm_num

private lemma p322_cell_L1 :
    (p322 0 1 0 (e322 (Sum.inl 1)) + p322 1 1 0 (e322 (Sum.inl 1)) -
      p322 1 1 0 (e322 (Sum.inl 1)) - p322 0 1 2 (e322 (Sum.inl 1))) =
    -(1223808498901844950 : ℝ) / 5290914386829241163 := by
  have hB1 : bob322 (e322 (Sum.inl 1)) = stereoPOVM true (-2 / 15) (3 / 14) :=
    by simp [bob322, e322]
  rw [p322_eq_born322Stereo 0 1 (show alice322 0 = stereoPOVM true (5 / 19) (3 / 14) from rfl) hB1,
      p322_eq_born322Stereo 1 1 (show alice322 0 = stereoPOVM true (5 / 19) (3 / 14) from rfl) hB1,
      p322_eq_born322Stereo 0 1 (show alice322 2 = stereoPOVM true (6 / 11) (9 / 17) from rfl) hB1]
  simp only [born322Stereo, stereoVec0, stereoVec1, ct322, st322,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  norm_num

private lemma p322_cell_L2 :
    (p322 0 1 0 (e322 (Sum.inl 2)) + p322 1 1 0 (e322 (Sum.inl 2)) -
      p322 0 1 0 (e322 (Sum.inl 2)) - p322 1 1 1 (e322 (Sum.inl 2))) =
    -(12554140999071450636 : ℝ) / 148929494641326915245 := by
  have hB2 : bob322 (e322 (Sum.inl 2)) = stereoPOVM true (-4 / 11) (-18 / 19) :=
    by simp [bob322, e322]
  rw [p322_eq_born322Stereo 0 1 (show alice322 0 = stereoPOVM true (5 / 19) (3 / 14) from rfl) hB2,
      p322_eq_born322Stereo 1 1 (show alice322 0 = stereoPOVM true (5 / 19) (3 / 14) from rfl) hB2,
      p322_eq_born322Stereo 1 1 (show alice322 1 = stereoPOVM true (-1 / 20) (6 / 13) from rfl) hB2]
  simp only [born322Stereo, stereoVec0, stereoVec1, ct322, st322,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  norm_num

private lemma p322_cell_C0 :
    (2 * (p322 0 1 0 (e322 (Sum.inr (zeroUncovered le_rfl le_rfl))) +
          p322 1 1 0 (e322 (Sum.inr (zeroUncovered le_rfl le_rfl)))) -
      p322 0 1 0 (e322 (Sum.inr (zeroUncovered le_rfl le_rfl))) -
      p322 0 1 1 (e322 (Sum.inr (zeroUncovered le_rfl le_rfl))) -
      p322 0 1 2 (e322 (Sum.inr (zeroUncovered le_rfl le_rfl)))) =
    -(12337566050451387493161 : ℝ) / 86099033236590955042070 := by
  have hB3 : bob322 (e322 (Sum.inr (zeroUncovered le_rfl le_rfl))) =
    stereoPOVM false (-1 / 6) (1 / 15) := by
    simp [bob322, e322]
  rw [p322_eq_born322Stereo 0 1 (show alice322 0 = stereoPOVM true (5 / 19) (3 / 14) from rfl) hB3,
      p322_eq_born322Stereo 1 1 (show alice322 0 = stereoPOVM true (5 / 19) (3 / 14) from rfl) hB3,
      p322_eq_born322Stereo 0 1 (show alice322 1 = stereoPOVM true (-1 / 20) (6 / 13) from rfl) hB3,
      p322_eq_born322Stereo 0 1 (show alice322 2 = stereoPOVM true (6 / 11) (9 / 17) from rfl) hB3]
  simp only [born322Stereo, stereoVec0, stereoVec1, ct322, st322,
    show (1 : Fin 2) ≠ 0 by decide, Bool.false_eq_true, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im]
  norm_num

private lemma p322_cell_C1 :
    (2 * (p322 0 1 0 (e322 (Sum.inr oneUncovered32)) +
          p322 1 1 0 (e322 (Sum.inr oneUncovered32))) -
      p322 1 1 0 (e322 (Sum.inr oneUncovered32)) -
      p322 1 1 1 (e322 (Sum.inr oneUncovered32)) -
      p322 1 1 2 (e322 (Sum.inr oneUncovered32))) =
    -(17685170288784126718105 : ℝ) / 38295070541829260089756 := by
  have hB4 : bob322 (e322 (Sum.inr oneUncovered32)) = stereoPOVM true (4 / 7) (-3 / 5) := by
    have hne : oneUncovered32.val ≠ (zeroUncovered (X := 3) (A := 2) le_rfl le_rfl).val :=
      fun h => by
        have hv := congrArg (fun f : Fin 3 → Fin 2 => (f 0).val) h
        simp [oneUncovered32, zeroUncovered] at hv
    simp [bob322, e322, hne]
  rw [p322_eq_born322Stereo 0 1 (show alice322 0 = stereoPOVM true (5 / 19) (3 / 14) from rfl) hB4,
      p322_eq_born322Stereo 1 1 (show alice322 0 = stereoPOVM true (5 / 19) (3 / 14) from rfl) hB4,
      p322_eq_born322Stereo 1 1 (show alice322 1 = stereoPOVM true (-1 / 20) (6 / 13) from rfl) hB4,
      p322_eq_born322Stereo 1 1 (show alice322 2 = stereoPOVM true (6 / 11) (9 / 17) from rfl) hB4]
  simp only [born322Stereo, stereoVec0, stereoVec1, ct322, st322,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  norm_num

/-- **Theorem 18(1) — Exact Rational ZCG Bell Violation (`F̃(p322) < 0`):** -/
theorem evalBell_p322_eq :
    evalBell (facetFamilyMulti 3 2 le_rfl le_rfl) p322 =
      -(656014483998846183784752711756084721027 : ℝ) /
        17466061480310734447441747793236781701420 := by
  have hns : IsNormalizedNS Finset.univ p322 :=
    isNormalizedNS_of_isQuantum (isQuantum_of_isQuantumDim isQuantumDim_p322)
  rw [evalBell_322_cell_formula p322 hns]
  dsimp only
  rw [p322_cell_L0, p322_cell_L1, p322_cell_L2, p322_cell_C0, p322_cell_C1]
  norm_num

theorem not_isLocalOn_p322 : ¬ IsLocalOn Finset.univ p322 := fun hloc => by
  have hnn := evalBell_nonneg_of_isLocalOn (facetFamilyMulti 3 2 le_rfl le_rfl) hloc
  rw [evalBell_p322_eq] at hnn
  norm_num at hnn

/-- Helper: any two non-antipodal/distinct stereographic POVMs (`sign = true`) have trivial
commutant `ℂ I_2` on `ℂ^2`. -/
lemma commutant_two_stereo_eq_scalar {u₀ w₀ u₁ w₁ : ℝ}
    (hne0 : 1 + u₀ * u₁ + w₀ * w₁ ≠ 0) (hne1 : u₁ - u₀ ≠ 0)
    {T : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : T * stereoPOVM true u₀ w₀ 0 = stereoPOVM true u₀ w₀ 0 * T)
    (h01 : T * stereoPOVM true u₀ w₀ 1 = stereoPOVM true u₀ w₀ 1 * T)
    (h10 : T * stereoPOVM true u₁ w₁ 0 = stereoPOVM true u₁ w₁ 0 * T) :
    ∃ μ : ℂ, T = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hc0 : (((1 + u₀ ^ 2 + w₀ ^ 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (stereo_den_pos u₀ w₀)))
  have hc1 : (((1 + u₁ ^ 2 + w₁ ^ 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (stereo_den_pos u₁ w₁)))
  have hn0 : (∑ k : Fin 2, star (stereoVec0 true u₀ w₀ k) * stereoVec0 true u₀ w₀ k) ≠ 0 := by
    rw [stereoVec0_norm_sq]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt (stereo_den_pos u₀ w₀))
  have hn0' : (∑ k : Fin 2, star (stereoVec1 true u₀ w₀ k) * stereoVec1 true u₀ w₀ k) ≠ 0 := by
    rw [stereoVec1_norm_sq]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt (stereo_den_pos u₀ w₀))
  have hn1 : (∑ k : Fin 2, star (stereoVec0 true u₁ w₁ k) * stereoVec0 true u₁ w₁ k) ≠ 0 := by
    rw [stereoVec0_norm_sq]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt (stereo_den_pos u₁ w₁))
  rcases exists_eigval_of_comm_rank1 hc0 hn0 h00 with ⟨l0, hl0⟩
  rcases exists_eigval_of_comm_rank1 hc0 hn0' h01 with ⟨l1, hl1⟩
  rcases exists_eigval_of_comm_rank1 hc1 hn1 h10 with ⟨μ, hμ⟩
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), ⟨-u₀, w₀⟩; ⟨u₀, w₀⟩, (1 : ℂ)]
  let d0 : ℝ := 1 + u₀ ^ 2 + w₀ ^ 2
  have hd0 : d0 ≠ 0 := ne_of_gt (stereo_den_pos u₀ w₀)
  have hinv0 : d0⁻¹ * (1 + u₀ ^ 2 + w₀ ^ 2) = 1 := inv_mul_cancel₀ hd0
  let Binv : Matrix (Fin 2) (Fin 2) ℂ := (((d0⁻¹ : ℝ) : ℂ)) • Bᴴ
  have hL : Binv * B = 1 := by
    ext i j; revert i j
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_,
      ?_⟩⟩ <;>
    (simp only [Binv, B, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, smul_eq_mul, Complex.star_def]
     apply Complex.ext <;>
       simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
         Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
         Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im])
    all_goals first
      | ring1
      | (calc _ = d0⁻¹ * (1 + u₀ ^ 2 + w₀ ^ 2) := by ring
              _ = 1 := hinv0)
  have hR : B * Binv = 1 := by
    ext i j; revert i j
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_,
      ?_⟩⟩ <;>
    (simp only [Binv, B, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, smul_eq_mul, Complex.star_def]
     apply Complex.ext <;>
       simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
         Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
         Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im])
    all_goals first
      | ring1
      | (calc _ = d0⁻¹ * (1 + u₀ ^ 2 + w₀ ^ 2) := by ring
              _ = 1 := hinv0)
  refine ⟨μ, eq_smul_one_of_eigenvector_basis hL hR (lam := ![l0, l1]) ?_ hμ ?_⟩
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hc : (fun i => B i 0) = stereoVec0 true u₀ w₀ := by
        ext i; revert i; exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
      rw [hc]; exact hl0
    · have hc : (fun i => B i 1) = stereoVec1 true u₀ w₀ := by
        ext i; revert i; exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
      rw [hc]; exact hl1
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · intro h0
      have hre := congrArg Complex.re h0
      simp only [Binv, B, stereoVec0, ↓reduceIte, Matrix.smul_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
        Complex.one_im, Complex.zero_re] at hre
      have hmul : d0⁻¹ * (1 + u₀ * u₁ + w₀ * w₁) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with hd | hu
      · exact inv_ne_zero hd0 hd
      · exact hne0 hu
    · intro h0
      have hre := congrArg Complex.re h0
      simp only [Binv, B, stereoVec0, ↓reduceIte, Matrix.smul_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
        Complex.one_im, Complex.zero_re] at hre
      have hmul : d0⁻¹ * (u₁ - u₀) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with hd | hu
      · exact inv_ne_zero hd0 hd
      · exact hne1 hu

/-- **Theorem 18(1) — Alice algebraic irreducibility on `ℂ^2`:** Trivial commutant `ℂ I_2`. -/
theorem commutant_alice322_eq_scalar {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hcomm : ∀ x a, T * alice322 x a = alice322 x a * T) :
    ∃ μ : ℂ, T = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  commutant_two_stereo_eq_scalar (by norm_num) (by norm_num) (hcomm 0 0) (hcomm 0 1) (hcomm 1 0)

/-- **Theorem 18(1) — Bob algebraic irreducibility on `ℂ^2`:** Trivial commutant `ℂ I_2`. -/
theorem commutant_bob322_eq_scalar {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hcomm : ∀ y b, T * bob322 y b = bob322 y b * T) :
    ∃ μ : ℂ, T = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let e := equivMulti (X := 3) (A := 2) le_rfl le_rfl
  have hB0 : bob322 (e (Sum.inl 0)) = stereoPOVM true (7 / 4) (-3 / 19) := by simp [bob322, e]
  have hB1 : bob322 (e (Sum.inl 1)) = stereoPOVM true (-2 / 15) (3 / 14) := by simp [bob322, e]
  have h00 := hcomm (e (Sum.inl 0)) 0; rw [hB0] at h00
  have h01 := hcomm (e (Sum.inl 0)) 1; rw [hB0] at h01
  have h10 := hcomm (e (Sum.inl 1)) 0; rw [hB1] at h10
  exact commutant_two_stereo_eq_scalar (by norm_num) (by norm_num) h00 h01 h10

end Witness322


end SharpBell

end

end Papers.bell_setting_bound
