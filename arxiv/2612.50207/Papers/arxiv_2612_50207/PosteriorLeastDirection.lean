/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BlockNormalizationScalar
public import Papers.arxiv_2612_50207.SimpleLeadingDirection
public import Papers.arxiv_2612_50207.PosteriorUnshiftedRidgeDirection
import Mathlib.Tactic

/-! # The least posterior eigendirection and the fitted ridge directions in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "Mat" => Matrix I I ℝ

/-- Every nonzero eigenvector at the simple posterior minimum spans the selected
shifted ridge line. Normalizing each block leaves one common sign. -/
theorem least_posterior_eigenvector_shifted_direction (S : Mat) (hS : S.IsHermitian)
    (γx γy ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (dim : 2 ≤ N) :
    let K := posteriorOracleMatrix S γx γy ρ
    let hK := posteriorOracleMatrix_isHermitian S hS γx γy ρ
    let κ₁ := hK.eigenvalues₀ ⟨N - 1, by omega⟩
    let κ₂ := hK.eigenvalues₀ ⟨N - 2, by omega⟩
    let ε := (1 - ρ ^ 2) * κ₁ / ρ ^ 2
    let x := oracleRidgePenalty γx ρ - ε
    let y := oracleRidgePenalty γy ρ - ε
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    let u := selectedRidgeDirection x y ((0 : Fin 2).castLE dim) S
    κ₁ < κ₂ → B.PosDef → ∀ w : I → ℝ, w ≠ 0 → K *ᵥ w = κ₁ • w →
      (∃ a : ℝ, a ≠ 0 ∧ w = a • u) ∧
      HasUnitBlocks (normalizeBlocks w) ∧ HasUnitBlocks (normalizeBlocks u) ∧
      (normalizeBlocks w = normalizeBlocks u ∨ normalizeBlocks w = -normalizeBlocks u) := by
  intro K hK κ₁ κ₂ ε x y B u hgap hB w hw he
  let k := (0 : Fin 2).castLE dim
  let j := (1 : Fin 2).castLE dim
  have hr : 0 < 1 - ρ ^ 2 :=
    sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))
  have hl := isLeast_spectrum_last_eigenvalue K hK (by omega : 0 < N)
  have hfirst : selectedRidgeRoot x y k S = ρ :=
    shifted_leading_ridge_root_of_least_posterior_eigenvalue S γx γy ρ κ₁ hS hρ hρ₁ hl hB
      (by omega)
  let M := ‖B‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hBM : B ≤ M • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one]
    apply le_algebraMap_of_spectrum_le (ha := hB.isHermitian)
    intro r hrB
    exact (Real.le_norm_self r).trans ((spectrum.norm_le_norm_of_mem hrB).trans
      (le_add_of_nonneg_right zero_le_one))
  have hsecond : selectedRidgeRoot x y j S ≤ ρ - (1 - ρ ^ 2) * (κ₂ - κ₁) / (ρ * M) :=
    shifted_second_ridge_root_le_of_posterior_gap S γx γy ρ κ₁ (κ₂ - κ₁) M hS hρ hρ₁ dim
      rfl (by change κ₁ + (κ₂ - κ₁) ≤ κ₂; linarith) (sub_pos.mpr hgap) hB hM hBM
  have hstrict := hsecond.trans_lt (sub_lt_self ρ
    (div_pos (mul_pos hr (sub_pos.mpr hgap)) (mul_pos hρ hM)))
  have hC : (ridgeCrossMatrix S).IsHermitian := by
    apply IsHermitian.ext
    intro i j
    cases i <;> cases j <;> first | exact hS.apply _ _ | simp [ridgeCrossMatrix]
  obtain ⟨F, hf, hu⟩ := selectedRidgeBasis_spec_of_basis S (OrderedPencilBasis.ofPosDef _ _ hC hB)
  have hroot : F.root k = ρ := (hf k).trans hfirst
  have hsep : F.root j < F.root k := by rw [hf j, hroot]; exact hstrict
  have hwEq : ridgeCrossMatrix S *ᵥ w = ρ • (B *ᵥ w) :=
    (posterior_eigenpair_iff_shifted_ridge_equation S γx γy ρ κ₁ hρ.ne' hr.ne' w).mp he
  obtain ⟨a, ha, haw⟩ :=
    F.exists_nonzero_smul_leading_of_eigen dim hsep w hw (by rw [hroot]; exact hwEq)
  have hwu : w = a • u := by rw [haw, hu k]
  have huEq : ridgeCrossMatrix S *ᵥ u = ρ • (B *ᵥ u) := by
    simpa only [hu k, hroot] using F.eigen k
  have hune : u ≠ 0 := fun hz ↦ hw (by rw [hwu, hz, smul_zero])
  refine ⟨⟨a, ha, hwu⟩, hasUnitBlocks_of_ridge_eigenvector S hB hρ.ne' w hw hwEq,
    hasUnitBlocks_of_ridge_eigenvector S hB hρ.ne' u hune huEq, ?_⟩
  rw [hwu]
  exact normalizeBlocks_smul_eq_or_neg u ha

end Papers.arxiv_2612_50207
