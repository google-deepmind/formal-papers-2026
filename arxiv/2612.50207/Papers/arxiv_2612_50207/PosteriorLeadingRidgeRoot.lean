/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorRidgeShift
public import Papers.arxiv_2612_50207.PencilLeadingCertificate
public import Papers.arxiv_2612_50207.MeasurableRidgeBasis
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! # The leading shifted ridge root at the smallest posterior eigenvalue -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- For a real symmetric matrix of positive dimension, the last eigenvalue in decreasing
order is the least point of the real spectrum, including at repeated eigenvalues. -/
theorem isLeast_spectrum_last_eigenvalue {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (hA : A.IsHermitian) (dim : 0 < Fintype.card d) :
    IsLeast (spectrum ℝ A) (hA.eigenvalues₀ ⟨Fintype.card d - 1, by omega⟩) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))
  rw [hA.spectrum_real_eq_range_eigenvalues]
  constructor
  · refine ⟨e ⟨Fintype.card d - 1, by omega⟩, ?_⟩
    simp [IsHermitian.eigenvalues, e]
  · rintro _ ⟨i, rfl⟩
    apply hA.eigenvalues₀_antitone
    change (e.symm i).val ≤ Fintype.card d - 1
    have := (e.symm i).isLt
    omega

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
variable (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (γx γy ρ κ : ℝ)
local notation "K" => posteriorOracleMatrix S γx γy ρ
local notation "ε" => ((1 - ρ ^ 2) * κ / ρ ^ 2)
local notation "x" => (oracleRidgePenalty γx ρ - ε)
local notation "y" => (oracleRidgePenalty γy ρ - ε)
local notation "B" => ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y

/-- At the smallest posterior eigenvalue the shifted ridge pencil has leading signed root
ρ. Only positive definiteness of its metric is needed, and the eigenvalue may be repeated. -/
theorem shifted_leading_ridge_root_of_least_posterior_eigenvalue
    (hS : S.IsHermitian) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hκ : IsLeast (spectrum ℝ K) κ) (hB : (B).PosDef) (dim : 0 < Fintype.card I) :
    selectedRidgeRoot x y ⟨0, dim⟩ S = ρ := by
  classical
  have hr : 0 < 1 - ρ ^ 2 :=
    sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))
  have hK := posteriorOracleMatrix_isHermitian S hS γx γy ρ
  have hlower : κ • (1 : Matrix I I ℝ) ≤ K := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (algebraMap_le_of_le_spectrum (a := K) (fun z hz ↦ hκ.2 hz) hK)
  have hupper : (ρ • B - ridgeCrossMatrix S).PosSemidef := by
    rw [posterior_shifted_ridge_identity S γx γy ρ κ hρ.ne' hr.ne']
    exact (Matrix.le_iff.mp hlower).smul (div_nonneg hr.le hρ.le)
  obtain ⟨i, hi⟩ := hK.spectrum_real_eq_range_eigenvalues ▸ hκ.1
  let w := (hK.eigenvectorBasis i).ofLp
  have hw : w ≠ 0 := fun h ↦ hK.eigenvectorBasis.toBasis.ne_zero i
    (WithLp.ofLp_injective 2 h)
  have he : K *ᵥ w = κ • w := by rw [← hi]; exact hK.mulVec_eigenvectorBasis i
  have hC : (ridgeCrossMatrix S).IsHermitian := by
    apply IsHermitian.ext
    intro a b
    cases a <;> cases b <;> first | exact hS.apply _ _ | simp [ridgeCrossMatrix]
  obtain ⟨F, hf, _⟩ := selectedRidgeBasis_spec_of_basis S
    (OrderedPencilBasis.ofPosDef _ _ hC hB)
  rw [← hf]
  exact F.leading_root_eq_of_posSemidef dim hupper hw
    ((posterior_eigenpair_iff_shifted_ridge_equation S γx γy ρ κ hρ.ne' hr.ne' w).mp he)

/-- For observed rows, take κ to be the last eigenvalue of the posterior matrix
in decreasing order. Positive definiteness of the shifted metric then identifies the
leading root at the finite-sample aspect ratios. -/
theorem empirical_shifted_leading_ridge_root {n : ℕ}
    (Z : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (dim : 0 < Fintype.card (Fin p ⊕ Fin q)) :
    let Sₙ := empiricalGram Z
    let γ₁ := (p : ℝ) / n
    let γ₂ := (q : ℝ) / n
    let hKₙ := posteriorOracleMatrix_isHermitian Sₙ (empiricalGram_posSemidef Z).isHermitian γ₁ γ₂ ρ
    let k₀ := hKₙ.eigenvalues₀ ⟨Fintype.card (Fin p ⊕ Fin q) - 1, by omega⟩
    let δ := (1 - ρ ^ 2) * k₀ / ρ ^ 2
    let ξ₁ := oracleRidgePenalty γ₁ ρ - δ
    let ξ₂ := oracleRidgePenalty γ₂ ρ - δ
    (ridgeMatrix Sₙ.toBlocks₁₁ Sₙ.toBlocks₂₂ ξ₁ ξ₂).PosDef →
      selectedRidgeRoot ξ₁ ξ₂ ⟨0, dim⟩ Sₙ = ρ := by
  intro Sₙ γ₁ γ₂ hKₙ k₀ δ ξ₁ ξ₂ hB'
  exact shifted_leading_ridge_root_of_least_posterior_eigenvalue Sₙ γ₁ γ₂ ρ k₀
    (empiricalGram_posSemidef Z).isHermitian hρ hρ₁
    (isLeast_spectrum_last_eigenvalue _ hKₙ dim) hB' dim

end Papers.arxiv_2612_50207
