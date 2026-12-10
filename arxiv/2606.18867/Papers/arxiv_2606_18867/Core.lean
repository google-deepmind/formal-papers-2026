/-
Copyright (c) 2026 Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson,
Michael I. Jordan, Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson, Michael I. Jordan,
  Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Star.Real

/-!
# Algebraic core: supports, blocks and the quadratic strategic risk

This file collects the finite-dimensional objects used throughout arXiv:2606.18867:

* the quadratic form `qf A x = xᵀ A x`;
* supports `S : Finset ι`, the retained index type `↥S` and the omitted index type
  `RIdx S = {i // i ∉ S}` (the set `R = [d] \ S`), the blocks `Σ_SS`, `Σ_SR`, `Σ_RS`, `Σ_RR`,
  restriction `θ_S`, `θ_R` and zero-extension of vectors, and the coordinate subspace `Θ(S)`;
* the bundle `StratData` of population quantities `(Σ, K = H⁻¹, θ*, σ²)` and the quadratic
  strategic risk `(θ − θ*)ᵀ Σ (θ − θ*) + (b + θᵀ K θ)² + σ²` (the right-hand side of the
  strategic MSE identity (16), Lemma A.4);
* `Σ_Sy` and identity (17), the conditional covariance `Σ_{R|S}`, the predictive loss
  `L_pred(S)`, the support-restricted least-squares coefficients `θ^LS_S(S)`, and the
  support-restricted Pythagorean identity (Lemma B.1).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18867

open Matrix

/-! ### Quadratic forms -/

section QF

variable {n : Type*} [Fintype n]

/-- The quadratic form `xᵀ A x`. -/
def qf (A : Matrix n n ℝ) (x : n → ℝ) : ℝ := x ⬝ᵥ (A *ᵥ x)

theorem qf_def (A : Matrix n n ℝ) (x : n → ℝ) : qf A x = x ⬝ᵥ (A *ᵥ x) := (rfl)

theorem qf_nonneg {A : Matrix n n ℝ} (hA : A.PosSemidef) (x : n → ℝ) : 0 ≤ qf A x := by
  simpa [qf] using hA.dotProduct_mulVec_nonneg x

theorem qf_pos {A : Matrix n n ℝ} (hA : A.PosDef) {x : n → ℝ} (hx : x ≠ 0) : 0 < qf A x := by
  simpa [qf] using hA.dotProduct_mulVec_pos hx

theorem qf_eq_zero_iff {A : Matrix n n ℝ} (hA : A.PosDef) {x : n → ℝ} :
    qf A x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    exact (qf_pos hA hx).ne' h
  · rintro rfl
    simp [qf]

theorem qf_zero_right (A : Matrix n n ℝ) : qf A 0 = 0 := by simp [qf]

theorem qf_smul (A : Matrix n n ℝ) (c : ℝ) (x : n → ℝ) : qf A (c • x) = c ^ 2 * qf A x := by
  simp only [qf, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem qf_neg (A : Matrix n n ℝ) (x : n → ℝ) : qf A (-x) = qf A x := by
  simp [qf, mulVec_neg]

/-- `xᵀ (A − B) x = xᵀ A x − xᵀ B x`. -/
theorem qf_matrix_sub (A B : Matrix n n ℝ) (x : n → ℝ) : qf (A - B) x = qf A x - qf B x := by
  simp only [qf_def, sub_mulVec, dotProduct_sub]

/-- Polarisation for a symmetric matrix. -/
theorem qf_add {A : Matrix n n ℝ} (hA : A.IsSymm) (x y : n → ℝ) :
    qf A (x + y) = qf A x + 2 * (x ⬝ᵥ (A *ᵥ y)) + qf A y := by
  have hyx : y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]
  simp only [qf, mulVec_add, dotProduct_add, add_dotProduct, hyx]
  ring

theorem qf_sub {A : Matrix n n ℝ} (hA : A.IsSymm) (x y : n → ℝ) :
    qf A (x - y) = qf A x - 2 * (x ⬝ᵥ (A *ᵥ y)) + qf A y := by
  rw [sub_eq_add_neg, qf_add hA, qf_neg, mulVec_neg, dotProduct_neg]
  ring

/-- Symmetry of the bilinear form of a symmetric matrix. -/
theorem dotProduct_mulVec_comm {A : Matrix n n ℝ} (hA : A.IsSymm) (x y : n → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

theorem qf_add_smul {A : Matrix n n ℝ} (hA : A.IsSymm) (x v : n → ℝ) (t : ℝ) :
    qf A (x + t • v) = qf A x + 2 * t * (x ⬝ᵥ (A *ᵥ v)) + t ^ 2 * qf A v := by
  rw [qf_add hA, qf_smul, mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

end QF

theorem posDef_isSymm {n : Type*} {A : Matrix n n ℝ} (hA : A.PosDef) : A.IsSymm := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using hA.isHermitian

theorem posSemidef_isSymm {n : Type*} {A : Matrix n n ℝ} (hA : A.PosSemidef) : A.IsSymm := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using hA.isHermitian

/-! ### Supports and blocks -/

section Blocks

variable {ι : Type*}

/-- The omitted coordinates `R = [d] \ S`, as an index type. -/
abbrev RIdx (S : Finset ι) : Type _ := {i // i ∉ S}

/-- The coordinate subspace `Θ(S) = {θ : supp θ ⊆ S}`. -/
def Theta (S : Finset ι) : Set (ι → ℝ) := {θ | ∀ i, i ∉ S → θ i = 0}

theorem mem_Theta {S : Finset ι} {θ : ι → ℝ} : θ ∈ Theta S ↔ ∀ i, i ∉ S → θ i = 0 := (Iff.rfl)

/-- Restriction `θ_S` of a vector to the retained coordinates. -/
def vS (S : Finset ι) (v : ι → ℝ) : S → ℝ := fun i => v i

/-- Restriction `θ_R` of a vector to the omitted coordinates. -/
def vR (S : Finset ι) (v : ι → ℝ) : RIdx S → ℝ := fun i => v i

theorem vS_apply (S : Finset ι) (v : ι → ℝ) (i : S) : vS S v i = v i := (rfl)

theorem vR_apply (S : Finset ι) (v : ι → ℝ) (i : RIdx S) : vR S v i = v i := (rfl)

theorem vS_sub (S : Finset ι) (v w : ι → ℝ) : vS S (v - w) = vS S v - vS S w := (rfl)

theorem vR_sub (S : Finset ι) (v w : ι → ℝ) : vR S (v - w) = vR S v - vR S w := (rfl)

theorem vS_add (S : Finset ι) (v w : ι → ℝ) : vS S (v + w) = vS S v + vS S w := (rfl)

theorem vS_smul (S : Finset ι) (c : ℝ) (v : ι → ℝ) : vS S (c • v) = c • vS S v := (rfl)

/-- The block `A_SS`. -/
def bSS (A : Matrix ι ι ℝ) (S : Finset ι) : Matrix S S ℝ :=
  A.submatrix (fun i : S => (i : ι)) (fun i : S => (i : ι))

/-- The block `A_SR`. -/
def bSR (A : Matrix ι ι ℝ) (S : Finset ι) : Matrix S (RIdx S) ℝ :=
  A.submatrix (fun i : S => (i : ι)) (fun i : RIdx S => (i : ι))

/-- The block `A_RS`. -/
def bRS (A : Matrix ι ι ℝ) (S : Finset ι) : Matrix (RIdx S) S ℝ :=
  A.submatrix (fun i : RIdx S => (i : ι)) (fun i : S => (i : ι))

/-- The block `A_RR`. -/
def bRR (A : Matrix ι ι ℝ) (S : Finset ι) : Matrix (RIdx S) (RIdx S) ℝ :=
  A.submatrix (fun i : RIdx S => (i : ι)) (fun i : RIdx S => (i : ι))

theorem bSS_apply (A : Matrix ι ι ℝ) (S : Finset ι) (i j : S) : bSS A S i j = A i j := (rfl)

theorem bSR_apply (A : Matrix ι ι ℝ) (S : Finset ι) (i : S) (j : RIdx S) :
    bSR A S i j = A i j := (rfl)

theorem bRS_apply (A : Matrix ι ι ℝ) (S : Finset ι) (i : RIdx S) (j : S) :
    bRS A S i j = A i j := (rfl)

theorem bRR_apply (A : Matrix ι ι ℝ) (S : Finset ι) (i j : RIdx S) :
    bRR A S i j = A i j := (rfl)

theorem bSS_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) (S : Finset ι) : (bSS A S).PosDef :=
  hA.submatrix Subtype.val_injective

theorem bSS_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (S : Finset ι) :
    (bSS A S).PosSemidef :=
  hA.submatrix _

theorem bSS_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (S : Finset ι) : (bSS A S).IsSymm := by
  ext i j
  simp [bSS, ← hA.apply i j]

/-- The `S`-block of a diagonal matrix is diagonal. -/
theorem bSS_diagonal [DecidableEq ι] (S : Finset ι) (d : ι → ℝ) :
    bSS (diagonal d) S = diagonal fun i : S => d i := by
  ext i j
  rw [bSS_apply]
  by_cases h : i = j
  · subst h
    rw [diagonal_apply_eq, diagonal_apply_eq]
  · have h' : (i : ι) ≠ j := fun e => h (Subtype.ext e)
    rw [diagonal_apply_ne _ h, diagonal_apply_ne _ h']

theorem bRR_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (S : Finset ι) : (bRR A S).IsSymm := by
  ext i j
  simp [bRR, ← hA.apply i j]

theorem bRS_eq_transpose {A : Matrix ι ι ℝ} (hA : A.IsSymm) (S : Finset ι) :
    bRS A S = (bSR A S)ᵀ := by
  ext i j
  simp [bRS, bSR, ← hA.apply i j]

variable [DecidableEq ι]

/-- Zero-extension `(η, 0_R) ∈ Θ(S)` of a vector on the retained coordinates. -/
def extend (S : Finset ι) (η : S → ℝ) : ι → ℝ :=
  fun i => if h : i ∈ S then η ⟨i, h⟩ else 0

theorem extend_apply_mem (S : Finset ι) (η : S → ℝ) {i : ι} (h : i ∈ S) :
    extend S η i = η ⟨i, h⟩ := by simp [extend, h]

theorem extend_apply_not_mem (S : Finset ι) (η : S → ℝ) {i : ι} (h : i ∉ S) :
    extend S η i = 0 := by simp [extend, h]

theorem extend_mem_Theta (S : Finset ι) (η : S → ℝ) : extend S η ∈ Theta S :=
  fun _ h => extend_apply_not_mem S η h

@[simp] theorem vS_extend (S : Finset ι) (η : S → ℝ) : vS S (extend S η) = η := by
  funext i
  simp [vS, extend_apply_mem S η i.2]

@[simp] theorem vR_extend (S : Finset ι) (η : S → ℝ) : vR S (extend S η) = 0 := by
  funext i
  simp [vR, extend_apply_not_mem S η i.2]

theorem extend_vS_of_mem_Theta {S : Finset ι} {θ : ι → ℝ} (h : θ ∈ Theta S) :
    extend S (vS S θ) = θ := by
  funext i
  by_cases hi : i ∈ S
  · simp [extend_apply_mem _ _ hi, vS]
  · simp [extend_apply_not_mem _ _ hi, h i hi]

theorem extend_zero (S : Finset ι) : extend S 0 = 0 := by
  funext i
  by_cases hi : i ∈ S <;> simp [extend, hi]

theorem extend_sub (S : Finset ι) (η ζ : S → ℝ) :
    extend S (η - ζ) = extend S η - extend S ζ := by
  funext i
  by_cases hi : i ∈ S <;> simp [extend, hi]

theorem extend_add (S : Finset ι) (η ζ : S → ℝ) :
    extend S (η + ζ) = extend S η + extend S ζ := by
  funext i
  by_cases hi : i ∈ S <;> simp [extend, hi]

theorem extend_smul (S : Finset ι) (c : ℝ) (η : S → ℝ) :
    extend S (c • η) = c • extend S η := by
  funext i
  by_cases hi : i ∈ S <;> simp [extend, hi]

theorem extend_injective (S : Finset ι) : Function.Injective (extend S) := by
  intro η ζ h
  rw [← vS_extend S η, ← vS_extend S ζ, h]

variable [Fintype ι]

theorem sum_split (S : Finset ι) (f : ι → ℝ) :
    ∑ i, f i = ∑ i : S, f i + ∑ i : RIdx S, f i := by
  convert (Fintype.sum_subtype_add_sum_subtype (· ∈ S) f).symm

theorem mulVec_vS (A : Matrix ι ι ℝ) (S : Finset ι) (v : ι → ℝ) :
    vS S (A *ᵥ v) = bSS A S *ᵥ vS S v + bSR A S *ᵥ vR S v := by
  funext i
  simp only [vS, mulVec, dotProduct, Pi.add_apply, bSS, bSR, vR, submatrix_apply]
  exact sum_split S _

theorem mulVec_vR (A : Matrix ι ι ℝ) (S : Finset ι) (v : ι → ℝ) :
    vR S (A *ᵥ v) = bRS A S *ᵥ vS S v + bRR A S *ᵥ vR S v := by
  funext i
  simp only [vR, mulVec, dotProduct, Pi.add_apply, bRS, bRR, vS, submatrix_apply]
  exact sum_split S _

theorem dotProduct_split (S : Finset ι) (v w : ι → ℝ) :
    v ⬝ᵥ w = vS S v ⬝ᵥ vS S w + vR S v ⬝ᵥ vR S w := by
  simp only [dotProduct, vS, vR]
  exact sum_split S _

/-- Block expansion of a quadratic form. -/
theorem qf_split {A : Matrix ι ι ℝ} (hA : A.IsSymm) (S : Finset ι) (v : ι → ℝ) :
    qf A v = qf (bSS A S) (vS S v) + 2 * (vS S v ⬝ᵥ (bSR A S *ᵥ vR S v)) +
      qf (bRR A S) (vR S v) := by
  have hRS : vR S v ⬝ᵥ (bRS A S *ᵥ vS S v) = vS S v ⬝ᵥ (bSR A S *ᵥ vR S v) := by
    rw [bRS_eq_transpose hA, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  rw [qf, dotProduct_split S, mulVec_vS, mulVec_vR, dotProduct_add, dotProduct_add, hRS]
  simp only [qf]
  ring

theorem qf_extend {A : Matrix ι ι ℝ} (hA : A.IsSymm) (S : Finset ι) (η : S → ℝ) :
    qf A (extend S η) = qf (bSS A S) η := by
  rw [qf_split hA S, vS_extend, vR_extend]
  simp [qf]

theorem extend_dotProduct_mulVec (A : Matrix ι ι ℝ) (S : Finset ι) (η : S → ℝ) (v : ι → ℝ) :
    extend S η ⬝ᵥ (A *ᵥ v) = η ⬝ᵥ (vS S (A *ᵥ v)) := by
  rw [dotProduct_split S, vS_extend, vR_extend, zero_dotProduct, add_zero]

end Blocks

/-! ### Population data and the quadratic strategic risk -/

/-- The population quantities of the model in Section 2: the feature covariance `Σ ≻ 0`, the
inverse cost matrix `K = H⁻¹ ≻ 0`, the projection parameter `θ*`, and the residual variance
`σ² = E[ε²]`. -/
structure StratData (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The feature covariance `Σ`. -/
  Sig : Matrix ι ι ℝ
  /-- The inverse cost matrix `K = H⁻¹`. -/
  K : Matrix ι ι ℝ
  /-- The best linear projection coefficient `θ*`. -/
  thetaStar : ι → ℝ
  /-- The residual variance `σ²`. -/
  sigmaSq : ℝ
  Sig_posDef : Sig.PosDef
  K_posDef : K.PosDef

namespace StratData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : StratData ι)

theorem Sig_isSymm : D.Sig.IsSymm := posDef_isSymm D.Sig_posDef

theorem K_isSymm : D.K.IsSymm := posDef_isSymm D.K_posDef

/-- The quadratic strategic risk `(θ − θ*)ᵀ Σ (θ − θ*) + (b + θᵀ K θ)² + σ²`, i.e. the
right-hand side of the strategic MSE identity (16). -/
def mse (θ : ι → ℝ) (b : ℝ) : ℝ :=
  qf D.Sig (θ - D.thetaStar) + (b + qf D.K θ) ^ 2 + D.sigmaSq

theorem mse_def (θ : ι → ℝ) (b : ℝ) :
    D.mse θ b = qf D.Sig (θ - D.thetaStar) + (b + qf D.K θ) ^ 2 + D.sigmaSq := (rfl)

/-- The zero-intercept strategic risk `MSE_strat(θ) = MSE_strat(θ, 0)`. -/
def mse0 (θ : ι → ℝ) : ℝ := D.mse θ 0

theorem mse0_def (θ : ι → ℝ) :
    D.mse0 θ = qf D.Sig (θ - D.thetaStar) + (qf D.K θ) ^ 2 + D.sigmaSq := by
  simp [mse0, mse]

theorem sigmaSq_le_mse (θ : ι → ℝ) (b : ℝ) : D.sigmaSq ≤ D.mse θ b := by
  have := qf_nonneg D.Sig_posDef.posSemidef (θ - D.thetaStar)
  rw [mse]
  nlinarith [sq_nonneg (b + qf D.K θ)]

/-- The strategic optimum `OPT = min_{θ, b} MSE_strat(θ, b)` (4). -/
def OPT : ℝ := sInf (Set.range fun p : (ι → ℝ) × ℝ => D.mse p.1 p.2)

/-- The zero-intercept benchmark `OPT~ = min_θ MSE_strat(θ, 0)`. -/
def OPTt : ℝ := sInf (Set.range D.mse0)

/-- The support-restricted zero-intercept benchmark `OPT~(S) = min_{θ ∈ Θ(S)} MSE_strat(θ, 0)`. -/
def OPTtS (S : Finset ι) : ℝ := sInf (D.mse0 '' Theta S)

theorem OPT_def : D.OPT = sInf (Set.range fun p : (ι → ℝ) × ℝ => D.mse p.1 p.2) := (rfl)

theorem OPTt_def : D.OPTt = sInf (Set.range D.mse0) := (rfl)

theorem OPTtS_def (S : Finset ι) : D.OPTtS S = sInf (D.mse0 '' Theta S) := (rfl)

/-! #### Blocks of the population data -/

/-- `Σ_Sy = E[X_S Y] = (Σ θ*)_S`. -/
def SigSy (S : Finset ι) : S → ℝ := vS S (D.Sig *ᵥ D.thetaStar)

theorem SigSy_def (S : Finset ι) : D.SigSy S = vS S (D.Sig *ᵥ D.thetaStar) := (rfl)

/-- Identity (17): `Σ_Sy = Σ_SS θ*_S + Σ_SR θ*_R`. -/
theorem SigSy_eq (S : Finset ι) :
    D.SigSy S = bSS D.Sig S *ᵥ vS S D.thetaStar + bSR D.Sig S *ᵥ vR S D.thetaStar :=
  mulVec_vS _ _ _

/-- Retained coordinates of support-restricted least squares,
`θ^LS_S(S) = Σ_SS⁻¹ Σ_Sy`. -/
def thetaLSS (S : Finset ι) : S → ℝ := (bSS D.Sig S)⁻¹ *ᵥ D.SigSy S

theorem thetaLSS_def (S : Finset ι) : D.thetaLSS S = (bSS D.Sig S)⁻¹ *ᵥ D.SigSy S := (rfl)

theorem bSS_Sig_det_isUnit (S : Finset ι) : IsUnit (bSS D.Sig S).det :=
  (bSS_posDef D.Sig_posDef S).isUnit.map Matrix.detMonoidHom

theorem bSS_Sig_mulVec_thetaLSS (S : Finset ι) :
    bSS D.Sig S *ᵥ D.thetaLSS S = D.SigSy S := by
  rw [thetaLSS, mulVec_mulVec, mul_nonsing_inv _ (D.bSS_Sig_det_isUnit S), one_mulVec]

/-- `θ^LS_S(S) = θ*_S + Σ_SS⁻¹ Σ_SR θ*_R` (Lemma A.5, item 1). -/
theorem thetaLSS_eq (S : Finset ι) :
    D.thetaLSS S = vS S D.thetaStar + (bSS D.Sig S)⁻¹ *ᵥ (bSR D.Sig S *ᵥ vR S D.thetaStar) := by
  rw [thetaLSS, SigSy_eq, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ (D.bSS_Sig_det_isUnit S),
    one_mulVec]

/-- The conditional covariance `Σ_{R|S} = Σ_RR − Σ_RS Σ_SS⁻¹ Σ_SR`. -/
def SigRgS (S : Finset ι) : Matrix (RIdx S) (RIdx S) ℝ :=
  bRR D.Sig S - bRS D.Sig S * (bSS D.Sig S)⁻¹ * bSR D.Sig S

theorem SigRgS_def (S : Finset ι) :
    D.SigRgS S = bRR D.Sig S - bRS D.Sig S * (bSS D.Sig S)⁻¹ * bSR D.Sig S := (rfl)

/-- The predictive loss `L_pred(S) = θ*_Rᵀ Σ_{R|S} θ*_R`. -/
def Lpred (S : Finset ι) : ℝ := qf (D.SigRgS S) (vR S D.thetaStar)

theorem Lpred_def (S : Finset ι) : D.Lpred S = qf (D.SigRgS S) (vR S D.thetaStar) := (rfl)

/-- **Lemma B.1** (support-restricted Pythagorean identity). For `θ = (η, 0_R) ∈ Θ(S)`,
`(θ − θ*)ᵀ Σ (θ − θ*) = L_pred(S) + (η − θ^LS_S(S))ᵀ Σ_SS (η − θ^LS_S(S))`. -/
theorem lemB1_support_pythagorean (S : Finset ι) (η : S → ℝ) :
    qf D.Sig (extend S η - D.thetaStar) =
      D.Lpred S + qf (bSS D.Sig S) (η - D.thetaLSS S) := by
  set A := bSS D.Sig S
  set B := bSR D.Sig S
  set tR := vR S D.thetaStar
  set z := η - vS S D.thetaStar
  have hA : A.IsSymm := bSS_isSymm D.Sig_isSymm S
  have hAu : IsUnit A.det := D.bSS_Sig_det_isUnit S
  have hAinv : A⁻¹.IsSymm := by
    simpa [Matrix.IsSymm, transpose_nonsing_inv] using congrArg Inv.inv hA.eq
  set c := A⁻¹ *ᵥ (B *ᵥ tR)
  have hLS : η - D.thetaLSS S = z - c := by
    rw [thetaLSS_eq]
    simp only [z, c]
    abel
  have hAc : A *ᵥ c = B *ᵥ tR := by
    simp only [c, A]
    rw [mulVec_mulVec, mul_nonsing_inv _ hAu, one_mulVec]
  -- expand the left-hand side blockwise
  have hL : qf D.Sig (extend S η - D.thetaStar) =
      qf A z - 2 * (z ⬝ᵥ (B *ᵥ tR)) + qf (bRR D.Sig S) tR := by
    rw [qf_split D.Sig_isSymm S, vS_sub, vR_sub, vS_extend, vR_extend, zero_sub, qf_neg,
      mulVec_neg, dotProduct_neg]
    ring
  -- the Schur complement term
  have h1 : (bRS D.Sig S * A⁻¹ * B) *ᵥ tR = bRS D.Sig S *ᵥ c := by
    simp only [c, mulVec_mulVec, Matrix.mul_assoc]
  have h2 : tR ⬝ᵥ (bRS D.Sig S *ᵥ c) = c ⬝ᵥ (B *ᵥ tR) := by
    rw [bRS_eq_transpose D.Sig_isSymm S, mulVec_transpose, dotProduct_comm,
      ← dotProduct_mulVec]
  have hR : D.Lpred S = qf (bRR D.Sig S) tR - c ⬝ᵥ (B *ᵥ tR) := by
    rw [Lpred, SigRgS, qf, sub_mulVec, dotProduct_sub, h1, h2]
    rfl
  have hc : qf A c = c ⬝ᵥ (B *ᵥ tR) := by rw [qf, hAc]
  rw [hL, hR, hLS, qf_sub hA z c, hAc, hc]
  ring

end StratData

end Papers.arxiv_2606_18867
