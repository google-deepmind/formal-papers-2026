/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.ClassicalContinuity
public import Papers.arxiv_2611_30220.SpectralVariation

/-!
# The attained modulus of continuity of quantum subentropy

Theorem 13 of arXiv:2611.30220v1. The modulus and spectral extremizers are due to
Hanson and Datta. The upper bound follows by maximal coupling of the ordered spectra.
Diagonal density matrices realize the bound also at zero and on the plateau.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.SpectralContinuity

open Matrix Representations Continuity ClassicalCurve MixedQubit Set
open scoped BigOperators MatrixOrder ComplexOrder

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Reordering the eigenvalues preserves their mass and their subentropy. -/
theorem ordered_spectrum_law {A : Matrix D D ℂ} (hA : A.PosSemidef) (ht : A.trace = 1) :
    hA.isHermitian.eigenvalues₀ ∈ Set.range (simplexCoordinates (Fin (Fintype.card D))) ∧
      matrixSubentropy A = classicalSubentropy hA.isHermitian.eigenvalues₀ := by
  let e : Fin (Fintype.card D) ≃ D := Fintype.equivOfCardEq (Fintype.card_fin _)
  have h : hA.isHermitian.eigenvalues ∘ e = hA.isHermitian.eigenvalues₀ := by
    funext i
    change hA.isHermitian.eigenvalues₀ (e.symm (e i)) = _
    rw [e.symm_apply_apply]
  rw [← h]
  exact ⟨simplex_reindex _ (spectral_mem_simplexWeights hA ht) e,
    (subentropy_of_spectrum hA.isHermitian).trans (classical_subentropy_reindex _ e).symm⟩

/-- Absolute value and trace distance of real diagonal matrices require no ordering
or distinctness assumptions on the entries. -/
theorem diagonal_traceDistance (p q : D → ℝ) :
    traceDistance (diagonal (fun i ↦ (p i : ℂ))) (diagonal (fun i ↦ (q i : ℂ))) =
      totalVariation p q := by
  let w i := p i - q i
  let A := diagonal (fun i ↦ (w i : ℂ))
  let V := diagonal (fun i ↦ ((|w i| : ℝ) : ℂ))
  have hV : V.PosSemidef := PosSemidef.diagonal fun i ↦ by
    simp [Complex.le_def]
  have hA : A.IsHermitian := isHermitian_diagonal_iff.mpr fun i ↦ by
    change star (w i : ℂ) = _
    exact Complex.conj_ofReal _
  have habs : CFC.abs A = V := by
    rw [CFC.abs, CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) hV.nonneg, hA.isSelfAdjoint.star_eq]
    simp only [A, V, diagonal_mul_diagonal, ← Complex.ofReal_mul, abs_mul_abs_self]
  rw [traceDistance, diagonal_sub]
  change (CFC.abs (diagonal (fun i ↦ (p i : ℂ) - (q i : ℂ)))).trace.re / 2 = _
  simp_rw [← Complex.ofReal_sub]
  change (CFC.abs A).trace.re / 2 = _
  rw [habs]
  simp only [V, trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re, totalVariation, w]

/-- Ordered spectral variation reduces the quantum upper bound to the classical modulus. -/
theorem quantum_continuity_upper (m : ℕ) (hn : Fintype.card D = m + 2)
    {A B : Matrix D D ℂ} (hA : A.PosSemidef) (ha : A.trace = 1)
    (hB : B.PosSemidef) (hb : B.trace = 1) {δ : ℝ} (hδ : traceDistance A B ≤ δ) :
    |matrixSubentropy A - matrixSubentropy B| ≤ modulus m δ := by
  have hd := (ordered_spectrum_totalVariation_le hA.isHermitian hB.isHermitian).trans hδ
  have hnon : 0 ≤ totalVariation hA.isHermitian.eigenvalues₀ hB.isHermitian.eigenvalues₀ :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
  obtain ⟨hp, hv⟩ := ordered_spectrum_law hA ha
  obtain ⟨hq, hw⟩ := ordered_spectrum_law hB hb
  rw [hv, hw]
  exact (classical_modulus_isGreatest m (X := Fin (Fintype.card D)) (by simpa using hn)
    (hnon.trans hd)).2 ⟨_, _, hp, hq, hd, rfl⟩

/-- The set of absolute subentropy differences over a trace-distance ball. -/
@[expose] def quantumDifferences (D : Type*) [Fintype D] [DecidableEq D] (δ : ℝ) : Set ℝ :=
  {v | ∃ A B : Matrix D D ℂ, A.PosSemidef ∧ A.trace = 1 ∧ B.PosSemidef ∧ B.trace = 1 ∧
    traceDistance A B ≤ δ ∧ v = |matrixSubentropy A - matrixSubentropy B|}

/-- The supremum in Theorem 13 is attained, including at the uniform endpoint and above. -/
theorem quantum_modulus_isGreatest (m : ℕ) (hn : Fintype.card D = m + 2)
    {δ : ℝ} (hδ : 0 ≤ δ) : IsGreatest (quantumDifferences D δ) (modulus m δ) := by
  obtain ⟨p, q, hp, hq, hd, hv⟩ := classical_modulus_attained m hn hδ
  refine ⟨⟨_, _, (diagonal_density hp).1, (diagonal_density hp).2,
    (diagonal_density hq).1, (diagonal_density hq).2, ?_, hv.symm⟩, ?_⟩
  · rw [diagonal_traceDistance, hd]
    exact min_le_left ..
  · rintro _ ⟨A, B, hA, ha, hB, hb, hdist, rfl⟩
    exact quantum_continuity_upper m hn hA ha hB hb hdist

/-- The supremum equals the paper's modulus for every nonnegative radius in dimension ≥ 2. -/
theorem quantum_modulus_supremum (m : ℕ) (hn : Fintype.card D = m + 2) {δ : ℝ}
    (hδ : 0 ≤ δ) : sSup (quantumDifferences D δ) = modulus m δ :=
  (quantum_modulus_isGreatest m hn hδ).csSup_eq

end Papers.arxiv_2611_30220.SpectralContinuity
