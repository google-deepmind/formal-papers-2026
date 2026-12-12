/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.QuantumModulus
public import Papers.arxiv_2611_30220.UniformErrorEndpoint
public import Papers.arxiv_2611_30220.PosteriorPointMass
public import Papers.arxiv_2611_30220.PointwiseDeterminant

/-!
# Equality on the plateau of the subentropy modulus

Once the trace-distance ball reaches the uniform endpoint, attaining the
modulus requires one state of minimum subentropy and one of maximum subentropy.
The minimum characterizes rank-one states and the maximum characterizes the
maximally mixed state.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.SpectralContinuity

open Matrix Set ClassicalCurve Representations Measurement Continuity MixedQubit
open scoped MatrixOrder ComplexOrder BigOperators

variable {D : Type*} [Fintype D] [DecidableEq D]

omit [Fintype D] in
private theorem uniform_diagonal (c : ℝ) :
    diagonal (fun _ : D ↦ (c : ℂ)) = c • (1 : Matrix D D ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.smul_apply, Complex.real_smul, h]

private theorem endpoints (m : ℕ) (hn : Fintype.card D = m + 2) {A : Matrix D D ℂ}
    (hA : A.PosSemidef) (ht : A.trace = 1) :
    0 ≤ matrixSubentropy A ∧ matrixSubentropy A ≤ phi m (uniformError m) ∧
      (matrixSubentropy A = 0 ↔ A.rank = 1) ∧
      (matrixSubentropy A = phi m (uniformError m) ↔ A = (1 / (Fintype.card D : ℝ)) • 1) := by
  let p := hA.isHermitian.eigenvalues
  have hp : p ∈ Set.range (simplexCoordinates D) := spectral_mem_simplexWeights hA ht
  obtain ⟨hpNonneg, hpSum⟩ := mem_simplexWeights.mp hp
  have hv : matrixSubentropy A = classicalSubentropy p := subentropy_of_spectrum hA.isHermitian
  have hz := classical_zero p hp
  have he (i : D) : 1 - p i ∈ Icc (0 : ℝ) 1 := by
    refine ⟨sub_nonneg.mpr ?_, by linarith [hpNonneg i]⟩
    rw [← hpSum]
    exact Finset.single_le_sum (fun j _ ↦ hpNonneg j) (Finset.mem_univ i)
  have hub (i : D) := classical_coordinate_bound_finite m hn p hp i
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by omega)
  refine ⟨hv ▸ hz.1, hv ▸ (hub i₀).trans (phi_le_uniform_max m (he i₀)), ?_, ?_⟩
  · rw [hv, hz.2]
    exact (DeterminantComparison.rank_one_iff_point_spectrum hA ht).symm
  constructor
  · intro hmax
    have hall (i : D) : p i = 1 / (Fintype.card D : ℝ) := by
      have heq : 1 - p i = uniformError m := by
        by_contra h
        exact ((hub i).trans_lt (phi_lt_uniform_max m (he i) h)).ne (hv.symm.trans hmax)
      rw [uniformError] at heq
      rw [hn]
      linarith
    let U := hA.isHermitian.eigenvectorUnitary
    let c := 1 / (Fintype.card D : ℝ)
    have hdiag : diagonal (fun i ↦ (p i : ℂ)) = c • (1 : Matrix D D ℂ) := by
      simpa only [hall] using (uniform_diagonal (D := D) c)
    calc
      A = U * diagonal (fun i ↦ (p i : ℂ)) * star U := hA.isHermitian.spectral_theorem
      _ = c • (1 : Matrix D D ℂ) := by
        rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          Unitary.coe_mul_star_self]
  · intro ha
    rw [ha, ← uniform_diagonal]
    change classicalSubentropy (fun _ : D ↦ (1 : ℝ) / Fintype.card D) = _
    rw [classical_subentropy_uniform (by omega), phi_uniform_endpoint, hn]

/-- The plateau value is log d minus the harmonic sum plus one. -/
theorem plateau_value (m : ℕ) (hn : Fintype.card D = m + 2) {δ : ℝ} (hd : uniformError m ≤ δ) :
    sSup (quantumDifferences D δ) =
      Real.log (Fintype.card D) - (harmonic (Fintype.card D) : ℝ) + 1 := by
  rw [quantum_modulus_supremum m hn ((uniformError_mem m).1.trans hd), modulus,
    min_eq_right hd, phi_uniform_endpoint, hn]

/-- Up to exchange, precisely a pure state and I/d achieve the plateau value. -/
theorem quantum_modulus_plateau_eq_iff (m : ℕ) (hn : Fintype.card D = m + 2)
    {A B : Matrix D D ℂ} (hA : A.PosSemidef) (ha : A.trace = 1)
    (hB : B.PosSemidef) (hb : B.trace = 1) {δ : ℝ} (hd : uniformError m ≤ δ) :
    |matrixSubentropy A - matrixSubentropy B| = sSup (quantumDifferences D δ) ↔
      (A.rank = 1 ∧ B = (1 / (Fintype.card D : ℝ)) • 1) ∨
      (B.rank = 1 ∧ A = (1 / (Fintype.card D : ℝ)) • 1) := by
  obtain ⟨a₀, a₁, ap, au⟩ := endpoints m hn hA ha
  obtain ⟨b₀, b₁, bp, bu⟩ := endpoints m hn hB hb
  rw [quantum_modulus_supremum m hn ((uniformError_mem m).1.trans hd), modulus, min_eq_right hd,
    ← ap, ← bp, ← au, ← bu]
  constructor
  · intro h
    rcases le_total (matrixSubentropy A) (matrixSubentropy B) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
      exact Or.inl ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
      exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨hp, hu⟩ | ⟨hp, hu⟩)
    · rw [hp, zero_sub, abs_neg, abs_of_nonneg b₀, hu]
    · rw [hp, sub_zero, abs_of_nonneg a₀, hu]

end Papers.arxiv_2611_30220.SpectralContinuity
