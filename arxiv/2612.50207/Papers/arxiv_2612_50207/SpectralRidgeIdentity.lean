/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeRoots
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The finite-sample spectral matrix and its ridge pencil in Corollary C.5 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix

variable {n p q : ℕ}
local notation "J" => Fin p ⊕ Fin q
local notation "M" => Matrix J J ℝ

/-- Block diagonal rescaling by the inverse square roots of two aspect ratios. -/
noncomputable def spectralScale (p q : ℕ) (gx gy : ℝ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  diagonal (Sum.elim (fun _ ↦ (Real.sqrt gx)⁻¹) (fun _ ↦ (Real.sqrt gy)⁻¹))

theorem spectralScale_transpose (p q : ℕ) (gx gy : ℝ) :
    (spectralScale p q gx gy)ᵀ = spectralScale p q gx gy := by
  simp [spectralScale]

theorem spectralScale_isUnit (p q : ℕ) {gx gy : ℝ} (hx : 0 < gx) (hy : 0 < gy) :
    IsUnit (spectralScale p q gx gy) := by
  apply Matrix.isUnit_diagonal.mpr
  apply Pi.isUnit_iff.mpr
  intro j
  cases j <;> simp [isUnit_iff_ne_zero, (Real.sqrt_pos.mpr hx).ne', (Real.sqrt_pos.mpr hy).ne']

/-- The columns of the two views are divided by √p and √q, respectively. -/
noncomputable def spectralRows (Z : Matrix (Fin n) J ℝ) : Matrix (Fin n) J ℝ :=
  Z * spectralScale p q p q

theorem spectralRows_apply (Z : Matrix (Fin n) J ℝ) (i : Fin n) :
    (∀ j, spectralRows Z i (.inl j) = Z i (.inl j) / Real.sqrt p) ∧
    (∀ j, spectralRows Z i (.inr j) = Z i (.inr j) / Real.sqrt q) := by
  constructor <;> intro j <;> simp [spectralRows, spectralScale, mul_diagonal, div_eq_mul_inv]

/-- The spectral procedure of Du et al. uses cross blocks UᵀV and VᵀU and
diagonal blocks −κ UᵀU and −κ VᵀV, with U=X/√p and V=Y/√q. -/
noncomputable def spectralMatrix (Z : Matrix (Fin n) J ℝ) (κ : ℝ) : M :=
  let T := (spectralRows Z)ᵀ * spectralRows Z
  fromBlocks ((-κ) • T.toBlocks₁₁) T.toBlocks₁₂ T.toBlocks₂₁ ((-κ) • T.toBlocks₂₂)

theorem spectralMatrix_isHermitian (Z : Matrix (Fin n) J ℝ) (κ : ℝ) :
    (spectralMatrix Z κ).IsHermitian := by
  let T := (spectralRows Z)ᵀ * spectralRows Z
  have ht : Tᵀ = T := by simp [T]
  have sym (i j : J) : T j i = T i j := congrFun (congrFun ht i) j
  change (fromBlocks ((-κ) • T.toBlocks₁₁) T.toBlocks₁₂ T.toBlocks₂₁ ((-κ) • T.toBlocks₂₂)).IsHermitian
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  ext (i|i) (j|j) <;>
    simp [toBlocks₁₁,toBlocks₁₂,toBlocks₂₁,toBlocks₂₂, sym]

private theorem scaledGram (Z : Matrix (Fin n) J ℝ) (hn : 0 < n) :
    let D := spectralScale p q ((p : ℝ)/n) ((q : ℝ)/n)
    (spectralRows Z)ᵀ * spectralRows Z = D * empiricalGram Z * D := by
  intro D
  let A := spectralScale p q p q
  have hd : D = Real.sqrt n • A := by
    ext i j
    by_cases hij : i = j
    · subst j
      cases i <;>
        simp [D,A,spectralScale,div_eq_mul_inv]
    · simp [D,A,spectralScale,hij]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have scal : Real.sqrt n * (n:ℝ)⁻¹ * Real.sqrt n = 1 := by
    rw [mul_right_comm, ← sq, Real.sq_sqrt (by positivity), mul_inv_cancel₀ hn']
  rw [hd]
  simp only [spectralRows,transpose_mul,spectralScale_transpose,empiricalGram,A,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul, Matrix.mul_assoc]
  rw [← mul_assoc (Real.sqrt n),scal,one_smul]

private theorem scalar_shift {g κ : ℝ} (hg : 0 < g) (hκ : 0 < κ) (L : ℝ) :
    (Real.sqrt g)⁻¹ * (κ * (g*L/κ)) * (Real.sqrt g)⁻¹ = L := by
  have hs := Real.sq_sqrt hg.le
  have hu := (Real.sqrt_pos.mpr hg).ne'
  field_simp [hκ.ne',hu]
  nlinarith only [congrArg (fun t ↦ L*t) hs]

/-- The exact congruence in eq:spectral-ridge-identity. It holds for every level L,
independently of whether L is a sample eigenvalue. The rows may use either centering. -/
theorem spectralRidge_identity (Z : Matrix (Fin n) J ℝ) (hn : 0 < n)
    (hp : 0 < p) (hq : 0 < q) {κ : ℝ} (hκ : 0 < κ) (L : ℝ) :
    let gx := (p : ℝ)/n
    let gy := (q : ℝ)/n
    let S := empiricalGram Z
    let D := spectralScale p q gx gy
    L • (1 : M) - spectralMatrix Z κ =
      D * (κ • ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ (gx*L/κ) (gy*L/κ) - ridgeCrossMatrix S) * D := by
  intro gx gy S D
  have hX := scalar_shift (show 0 < gx by dsimp [gx]; positivity) hκ L
  have hY := scalar_shift (show 0 < gy by dsimp [gy]; positivity) hκ L
  have gram : (spectralRows Z)ᵀ * spectralRows Z = D * S * D := scaledGram Z hn
  rw [spectralMatrix, gram]
  ext (i|i) (j|j)
  all_goals simp only [D,spectralScale,mul_diagonal,diagonal_mul,Matrix.smul_apply,smul_eq_mul,
    ridgeMatrix,ridgeCrossMatrix,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
    fromBlocks_apply₂₂,Matrix.sub_apply,Matrix.add_apply,Matrix.zero_apply,Matrix.one_apply,
    toBlocks₁₁,toBlocks₁₂,toBlocks₂₁,toBlocks₂₂,Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,
    Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,ite_false,Matrix.of_apply]
  · split_ifs <;> first | linear_combination -hX | ring
  · ring
  · ring
  · split_ifs <;> first | linear_combination -hY | ring

end Papers.arxiv_2612_50207
