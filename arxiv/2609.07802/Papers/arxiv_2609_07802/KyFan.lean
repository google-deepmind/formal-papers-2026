/-
Copyright (c) 2026 Luís Daniel Abreu, Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2609_07802.Defs
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef

/-!
# Variational representation (1.2)–(1.3)

Ky Fan's maximum principle (`m = 1`, `n = d`): `Σ_k σ_k(A) = max_{U ∈ 𝒰_d} Re tr(Uᴴ A)`,
attained at the unitary polar factor `𝒫(A) = V Wᴴ` of any singular value decomposition
`A = V Σ Wᴴ`; and the resulting variational formula for `α_ℂ(d)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07802

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder

/-- `(V, W)` are the unitary factors of a singular value decomposition `A = V Σ Wᴴ` with
`Σ = diag(σ(A))`. -/
def IsSVD {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (V W : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  V ∈ unitaryGroup (Fin d) ℂ ∧ W ∈ unitaryGroup (Fin d) ℂ ∧
    A = V * diagonal (fun j ↦ (singularValues A j : ℂ)) * Wᴴ

/-- With `W` the eigenvector unitary of `Aᴴ A`, the matrix `A W` has orthogonal columns:
`(A W)ᴴ (A W) = diag(λ(Aᴴ A))`. -/
theorem conjTranspose_mul_eigenvectorUnitary {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (A * ((isHermitian_conjTranspose_mul_self A).eigenvectorUnitary : Matrix _ _ ℂ))ᴴ *
      (A * ((isHermitian_conjTranspose_mul_self A).eigenvectorUnitary : Matrix _ _ ℂ)) =
      diagonal (fun j ↦ ((isHermitian_conjTranspose_mul_self A).eigenvalues j : ℂ)) := by
  have h := (isHermitian_conjTranspose_mul_self A).conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  rw [conjTranspose_mul, ← star_eq_conjTranspose]
  simpa [Matrix.mul_assoc, Function.comp_def] using h

theorem sq_singularValues {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    singularValues A j ^ 2 = (isHermitian_conjTranspose_mul_self A).eigenvalues j := by
  rw [singularValues_def, Real.sq_sqrt ((posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg j)]

theorem singularValues_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    0 ≤ singularValues A j := by
  rw [singularValues_def]; exact Real.sqrt_nonneg _

/-- Entrywise form of `conjTranspose_mul_eigenvectorUnitary`: the columns of `A W` are
orthogonal, the `j`-th having squared norm `σ_j(A)²`. -/
private lemma sum_star_mul_eigenvectorUnitary {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin d) :
    let B : Matrix (Fin d) (Fin d) ℂ :=
      A * ((isHermitian_conjTranspose_mul_self A).eigenvectorUnitary : Matrix _ _ ℂ)
    ∑ k, star (B k i) * B k j = if i = j then (singularValues A j : ℂ) ^ 2 else 0 := by
  intro B
  have := congrFun (congrFun (conjTranspose_mul_eigenvectorUnitary A) i) j
  rw [Matrix.mul_apply, diagonal_apply] at this
  simp only [conjTranspose_apply] at this
  rw [this]
  split_ifs with h
  · rw [h, ← Complex.ofReal_pow, sq_singularValues]
  · rfl

/-- If the columns of `B` are orthogonal with squared norms `σ_j²`, then the nonzero columns
rescaled by `σ_j⁻¹` form an orthonormal family. -/
private lemma orthonormal_scaled_columns {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ} {σ : Fin d → ℝ}
    (hcol : ∀ i j, ∑ k, star (B k i) * B k j = if i = j then (σ j : ℂ) ^ 2 else 0) :
    Orthonormal ℂ ({j | σ j ≠ 0}.domRestrict
      fun j ↦ WithLp.toLp 2 (fun i ↦ ((σ j : ℂ))⁻¹ * B i j)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  have hi' : (σ i : ℂ) ≠ 0 := by exact_mod_cast hi
  have key : ∑ k, (σ j : ℂ)⁻¹ * B k j * (starRingEnd ℂ) ((σ i : ℂ)⁻¹ * B k i)
      = (σ i : ℂ)⁻¹ * (σ j : ℂ)⁻¹ * ∑ k, star (B k i) * B k j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_inv₀, Complex.conj_ofReal, Complex.star_def]; ring
  simp only [Set.domRestrict_apply, PiLp.inner_apply, RCLike.inner_apply, Subtype.mk.injEq]
  rw [key, hcol]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; field_simp
  · simp [hij]

/-- If the columns of `B` are orthogonal with squared norms `σ_j²`, then `B = V diag(σ)` for
some unitary `V`. -/
private lemma exists_unitary_mul_diagonal {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ}
    {σ : Fin d → ℝ}
    (hcol : ∀ i j, ∑ k, star (B k i) * B k j = if i = j then (σ j : ℂ) ^ 2 else 0) :
    ∃ V ∈ unitaryGroup (Fin d) ℂ, B = V * diagonal (fun j ↦ (σ j : ℂ)) := by
  obtain ⟨b, hb⟩ :=
    (orthonormal_scaled_columns hcol).exists_orthonormalBasis_extension_of_card_eq (by simp)
  set V := (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.toMatrix b.toBasis with hV
  have hVij : ∀ i j, V i j = b j i := fun _ _ ↦ rfl
  refine ⟨V, (EuclideanSpace.basisFun (Fin d) ℂ).toMatrix_orthonormalBasis_mem_unitary b, ?_⟩
  ext i j
  rw [mul_diagonal, hVij]
  by_cases hj : σ j = 0
  · have h0 : star (fun k ↦ B k j) ⬝ᵥ (fun k ↦ B k j) = 0 := by
      have := hcol j j
      simp only [↓reduceIte, hj, Complex.ofReal_zero] at this
      simpa [dotProduct] using this
    rw [dotProduct_star_self_eq_zero] at h0
    simp [hj, congrFun h0 i]
  · have hj' : (σ j : ℂ) ≠ 0 := by exact_mod_cast hj
    rw [hb j hj]
    field_simp

/-- Every square complex matrix has a singular value decomposition. -/
theorem exists_isSVD {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ∃ V W, IsSVD A V W := by
  set hH := isHermitian_conjTranspose_mul_self A
  set W : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hW
  obtain ⟨V, hVu, hBV⟩ := exists_unitary_mul_diagonal (B := A * W)
    (sum_star_mul_eigenvectorUnitary A)
  have hWu : W ∈ unitaryGroup (Fin d) ℂ := hH.eigenvectorUnitary.property
  refine ⟨V, W, hVu, hWu, ?_⟩
  have hWW : W * Wᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hWu
  calc A = A * (W * Wᴴ) := by rw [hWW, Matrix.mul_one]
    _ = A * W * Wᴴ := by rw [Matrix.mul_assoc]
    _ = _ := by rw [hBV]

/-- `Re tr(X Σ) = Σ_k σ_k Re X_kk`. -/
theorem re_trace_mul_diagonal {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (σ : Fin d → ℝ) :
    (trace (X * diagonal (fun j ↦ (σ j : ℂ)))).re = ∑ k, (X k k).re * σ k := by
  simp [trace, mul_diagonal, Complex.re_sum, Complex.mul_re]

/-- Equation (1.2), second equality: the maximum is attained at the polar factor `V Wᴴ`. -/
theorem re_trace_polar {d : ℕ} {A V W : Matrix (Fin d) (Fin d) ℂ} (h : IsSVD A V W) :
    (trace ((V * Wᴴ)ᴴ * A)).re = ∑ k, singularValues A k := by
  obtain ⟨hV, hW, hA⟩ := h
  have hVV : Vᴴ * V = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hV
  have hWW : Wᴴ * W = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hW
  set D := diagonal (fun j ↦ (singularValues A j : ℂ))
  have : (V * Wᴴ)ᴴ * A = W * D * Wᴴ := by
    rw [hA, conjTranspose_mul, conjTranspose_conjTranspose]
    calc W * Vᴴ * (V * D * Wᴴ) = W * (Vᴴ * V) * D * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * D * Wᴴ := by rw [hVV, Matrix.mul_one]
  rw [this, trace_mul_comm, ← Matrix.mul_assoc, hWW, Matrix.one_mul]
  simp [D, trace_diagonal, Complex.re_sum]

/-- Equation (1.2), first equality: `Σ_k σ_k(A) = max_{U ∈ 𝒰_d} Re tr(Uᴴ A)`. -/
theorem isGreatest_re_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    IsGreatest {r | ∃ U ∈ unitaryGroup (Fin d) ℂ, r = (trace (Uᴴ * A)).re}
      (∑ k, singularValues A k) := by
  obtain ⟨V, W, h⟩ := exists_isSVD A
  obtain ⟨hV, hW, hA⟩ := h
  have hWs : Wᴴ ∈ unitaryGroup (Fin d) ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hW
  refine ⟨⟨V * Wᴴ, Submonoid.mul_mem _ hV hWs, (re_trace_polar ⟨hV, hW, hA⟩).symm⟩, ?_⟩
  rintro r ⟨U, hU, rfl⟩
  have hUs : Uᴴ ∈ unitaryGroup (Fin d) ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hU
  have hX : Wᴴ * Uᴴ * V ∈ unitaryGroup (Fin d) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hWs hUs) hV
  have : trace (Uᴴ * A) = trace (Wᴴ * Uᴴ * V * diagonal (fun j ↦ (singularValues A j : ℂ))) := by
    conv_lhs => rw [hA]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [this, re_trace_mul_diagonal]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h1 : (((Wᴴ * Uᴴ * V) k k)).re ≤ 1 :=
    (Complex.re_le_norm _).trans (entry_norm_bound_of_unitary hX k k)
  have h0 := singularValues_nonneg A k
  nlinarith

/-- Homogeneity of the nuclear norm: `Σ σ(c A) = c Σ σ(A)` for real `c ≥ 0`. -/
theorem sum_singularValues_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ k, singularValues ((c : ℂ) • A) k = c * ∑ k, singularValues A k := by
  have hre : ∀ U : Matrix (Fin d) (Fin d) ℂ,
      (trace (Uᴴ * ((c : ℂ) • A))).re = c * (trace (Uᴴ * A)).re := fun U ↦ by
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  obtain ⟨hmem, hub⟩ := isGreatest_re_trace A
  refine (isGreatest_re_trace ((c : ℂ) • A)).unique ⟨?_, ?_⟩
  · obtain ⟨U, hU, hUe⟩ := hmem
    exact ⟨U, hU, by rw [hre, ← hUe]⟩
  · rintro r ⟨U, hU, rfl⟩
    rw [hre]
    exact mul_le_mul_of_nonneg_left (hub ⟨U, hU, rfl⟩) hc

/-- Equation (1.3): `α_ℂ(d) = (d√d)⁻¹ 𝔼[max_{U ∈ 𝒰_d} Re tr(Uᴴ G_d)]`, `d ≥ 1`. -/
theorem alphaC_eq_variational (d : ℕ) (hd : 1 ≤ d) :
    alphaC d = 1 / ((d : ℝ) * Real.sqrt d) *
      ∫ G, sSup {r | ∃ U ∈ unitaryGroup (Fin d) ℂ, r = (trace (Uᴴ * G)).re}
        ∂(stdComplexGaussianMatrix d d) := by
  rw [alphaC_def, ← integral_const_mul]
  congr 1
  funext G
  rw [(isGreatest_re_trace G).csSup_eq]
  have hc : (((Real.sqrt d)⁻¹ : ℝ) : ℂ) = ((Real.sqrt d : ℂ))⁻¹ := Complex.ofReal_inv _
  rw [← hc, sum_singularValues_smul G (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  field_simp

end Papers.arxiv_2609_07802
