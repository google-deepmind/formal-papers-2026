/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorLeadingRidgeRoot
public import Papers.arxiv_2612_50207.PencilSecondRootBound
public import Papers.arxiv_2612_50207.LeastEigenvalueGap
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! # The second shifted ridge root in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- A lower bound for the Euclidean quadratic form of `tB − C` gives an upper
bound for the generalized Rayleigh quotient when `B ≤ M I`. -/
theorem rayleighQuotient_le_of_shifted_form_lower_bound {d : Type*} [Fintype d] [DecidableEq d]
    {C B : Matrix d d ℝ} {t l M : ℝ} (hB : B.PosDef) (hM : 0 < M)
    (hBM : B ≤ M • 1) (hl : 0 ≤ l) {v : d → ℝ} (hv : v ≠ 0)
    (hform : l * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((t • B - C) *ᵥ v)) :
    generalizedRayleighQuotient C B v ≤ t - l / M := by
  have hpos : 0 < v ⬝ᵥ (B *ᵥ v) := by simpa only [star_trivial] using hB.dotProduct_mulVec_pos hv
  have hmax := (Matrix.le_iff.mp hBM).dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at hmax
  have hscale : (l / M) * (v ⬝ᵥ (B *ᵥ v)) ≤ l * (v ⬝ᵥ v) := calc
    _ ≤ (l / M) * (M * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left hmax (div_nonneg hl hM.le)
    _ = _ := by field_simp
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hform
  unfold generalizedRayleighQuotient
  apply (div_le_iff₀ hpos).mpr
  linarith only [hscale.trans hform]

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
variable (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (γx γy ρ κ g M : ℝ)
local notation "K" => posteriorOracleMatrix S γx γy ρ
local notation "ε" => ((1 - ρ ^ 2) * κ / ρ ^ 2)
local notation "x" => (oracleRidgePenalty γx ρ - ε)
local notation "y" => (oracleRidgePenalty γy ρ - ε)
local notation "B" => ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y

/-- If the least posterior eigenvalue is separated by at least `g` from the next,
the second shifted ridge root is at most `ρ − (1−ρ²)g/(ρM)`. -/
theorem shifted_second_ridge_root_le_of_posterior_gap (hS : S.IsHermitian)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (dim : 2 ≤ Fintype.card I)
    (hκ : (posteriorOracleMatrix_isHermitian S hS γx γy ρ).eigenvalues₀
        ⟨Fintype.card I - 1, by omega⟩ = κ)
    (hgap : κ + g ≤ (posteriorOracleMatrix_isHermitian S hS γx γy ρ).eigenvalues₀
        ⟨Fintype.card I - 2, by omega⟩)
    (hg : 0 < g) (hB : (B).PosDef) (hM : 0 < M) (hBM : B ≤ M • 1) :
    selectedRidgeRoot x y ((1 : Fin 2).castLE dim) S ≤ ρ - (1 - ρ ^ 2) * g / (ρ * M) := by
  classical
  let a := (1 - ρ ^ 2) / ρ
  have hr : 0 < 1 - ρ ^ 2 :=
    sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))
  have ha : 0 ≤ a := div_nonneg hr.le hρ.le
  obtain ⟨u, _, _, horth⟩ := exists_least_eigenvector_gap K
    (posteriorOracleMatrix_isHermitian S hS γx γy ρ) dim κ g hκ hgap
  have hC : (ridgeCrossMatrix S).IsHermitian := by
    apply IsHermitian.ext
    intro i j
    cases i <;> cases j <;> first | exact hS.apply _ _ | simp [ridgeCrossMatrix]
  obtain ⟨F, hf, _⟩ := selectedRidgeBasis_spec_of_basis S
    (OrderedPencilBasis.ofPosDef _ _ hC hB)
  rw [← hf]
  apply F.second_root_le_of_orthogonal dim u
  intro v hv hvu
  have hform : (a * g) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((ρ • B - ridgeCrossMatrix S) *ᵥ v) := by
    rw [posterior_shifted_ridge_identity S γx γy ρ κ hρ.ne' hr.ne', smul_mulVec,
      dotProduct_smul, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (horth v hvu) ha
  have h := rayleighQuotient_le_of_shifted_form_lower_bound hB hM hBM
    (mul_nonneg ha hg.le) hv hform
  convert h using 1
  dsimp [a]
  ring

/-- At the empirical aspect ratios, a gap above the smallest posterior eigenvalue
gives a separated leading root at the shifted oracle penalties. -/
theorem empirical_shifted_ridge_root_gap {n p q : ℕ}
    (Z : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ) (ρ g M : ℝ)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hM : 0 < M)
    (dim : 2 ≤ Fintype.card (Fin p ⊕ Fin q)) :
    let Sₙ := empiricalGram Z
    let γ₁ := (p : ℝ) / n
    let γ₂ := (q : ℝ) / n
    let hKₙ := posteriorOracleMatrix_isHermitian Sₙ (empiricalGram_posSemidef Z).isHermitian γ₁ γ₂ ρ
    let κ₁ := hKₙ.eigenvalues₀ ⟨Fintype.card (Fin p ⊕ Fin q) - 1, by omega⟩
    let κ₂ := hKₙ.eigenvalues₀ ⟨Fintype.card (Fin p ⊕ Fin q) - 2, by omega⟩
    let εₙ := (1 - ρ ^ 2) * κ₁ / ρ ^ 2
    let ξ₁ := oracleRidgePenalty γ₁ ρ - εₙ
    let ξ₂ := oracleRidgePenalty γ₂ ρ - εₙ
    let Bₙ := ridgeMatrix Sₙ.toBlocks₁₁ Sₙ.toBlocks₂₂ ξ₁ ξ₂
    κ₁ + g ≤ κ₂ → Bₙ.PosDef → Bₙ ≤ M • 1 →
      selectedRidgeRoot ξ₁ ξ₂ ((0 : Fin 2).castLE dim) Sₙ = ρ ∧
      selectedRidgeRoot ξ₁ ξ₂ ((1 : Fin 2).castLE dim) Sₙ ≤
        ρ - (1 - ρ ^ 2) * g / (ρ * M) := by
  intro Sₙ γ₁ γ₂ hKₙ κ₁ κ₂ εₙ ξ₁ ξ₂ Bₙ hgap hB hBM
  constructor
  · exact empirical_shifted_leading_ridge_root Z ρ hρ hρ₁ (by omega) hB
  · exact shifted_second_ridge_root_le_of_posterior_gap Sₙ γ₁ γ₂ ρ κ₁ g M
      (empiricalGram_posSemidef Z).isHermitian hρ hρ₁ dim rfl hgap hg hB hM hBM

end Papers.arxiv_2612_50207
