/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.ExtremalEigenbasis

/-!
# All interior maximizers of the quantum continuity modulus

At a positive radius strictly below the uniform endpoint, the state with smaller
subentropy is pure. The distinguished eigenvector of the other state represents
this same pure state.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.SpectralContinuity

open Matrix Set Representations Measurement ClassicalCurve Continuity MixedQubit Pinching
open scoped MatrixOrder ComplexOrder BigOperators

variable {D : Type*} [Fintype D] [DecidableEq D] {m : ℕ}

private theorem native_spectral_distance {A B : Matrix D D ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    totalVariation hA.eigenvalues hB.eigenvalues ≤ traceDistance A B := by
  let e : Fin (Fintype.card D) ≃ D := Fintype.equivOfCardEq (Fintype.card_fin _)
  apply LE.le.trans _ (ordered_spectrum_totalVariation_le hA hB)
  exact le_of_eq (congrArg (fun r : ℝ ↦ r / 2)
    (e.symm.sum_comp (fun j ↦ |hA.eigenvalues₀ j - hB.eigenvalues₀ j|)))

private theorem conjugate_projection (U : Matrix.unitaryGroup D ℂ)
    (e : D ≃ Option (Fin (m + 1))) :
    let P := Unitary.conjStarAlgAut ℂ _ U (extremalDiagonal e 0)
    P.IsHermitian ∧ P * P = P ∧ P.trace = 1 := by
  obtain ⟨hh, hsq, htr⟩ := pure_diagonal_projection e
  let f := Unitary.conjStarAlgAut ℂ _ U
  have hs : IsSelfAdjoint (f (extremalDiagonal e 0)) := by
    change star (f _) = _
    rw [← map_star, hh.isSelfAdjoint.star_eq]
  exact ⟨hs, by rw [← map_mul, hsq], (trace_conjugate U _).trans htr⟩

private theorem interior_necessity (hn : Fintype.card D = m + 2) {δ : ℝ}
    (h0 : 0 < δ) (hu : δ < uniformError m) {R S : Matrix D D ℂ}
    (hR : R.PosSemidef) (hrt : R.trace = 1) (hS : S.PosSemidef) (hst : S.trace = 1)
    (hd : traceDistance R S ≤ δ) (hg : matrixSubentropy S - matrixSubentropy R = phi m δ) :
    R.rank = 1 ∧ S = extremalMatrix m δ R := by
  let p := hS.isHermitian.eigenvalues
  let q := hR.isHermitian.eigenvalues
  have ht := native_spectral_distance hS.isHermitian hR.isHermitian
  rw [traceDistance_comm S R] at ht
  rw [subentropy_of_spectrum hS.isHermitian, subentropy_of_spectrum hR.isHermitian] at hg
  obtain ⟨hz, shape⟩ := classical_interior_equality m hn p q (spectral_mem_simplexWeights hS hst)
    (spectral_mem_simplexWeights hR hrt) h0 hu (ht.trans hd) hg
  have hpt := (classical_zero q (spectral_mem_simplexWeights hR hrt)).2.mp hz
  have hrank := (DeterminantComparison.rank_one_iff_point_spectrum hR hrt).mpr hpt
  obtain ⟨f, V, heR⟩ := pure_spectral_basis hR hrt hn hrank
  have hr2 : R * R = R := heR ▸ (conjugate_projection V f).2.1
  obtain ⟨e, U, heS⟩ := extremal_spectral_basis hS hn shape
  let P := Unitary.conjStarAlgAut ℂ _ U (extremalDiagonal e 0)
  obtain ⟨hp, hp2, htr⟩ := conjugate_projection U e
  have hform : S = extremalMatrix m δ P := by
    rw [heS, extremalDiagonal_matrix e δ, extremalMatrix_conj]
  exact ⟨hrank, (interior_projection_alignment m hu R S P hR hr2 hrt hS hst hp hp2 htr
    hform hd).symm ▸ hform⟩

/-- The aligned pair realizes the exact distance and signed difference. -/
theorem aligned_pair_values (hn : Fintype.card D = m + 2) {δ : ℝ} (hδ : 0 ≤ δ)
    {R S : Matrix D D ℂ} (hR : R.PosSemidef) (hrt : R.trace = 1) (hr : R.rank = 1)
    (hs : S = extremalMatrix m δ R) :
    traceDistance R S = δ ∧ matrixSubentropy S - matrixSubentropy R = phi m δ := by
  obtain ⟨e, U, heR⟩ := pure_spectral_basis hR hrt hn hr
  have heS : S = Unitary.conjStarAlgAut ℂ _ U (extremalDiagonal e δ) := by
    rw [hs, heR, extremalDiagonal_matrix e δ, extremalMatrix_conj]
  rw [heS, heR, traceDistance_conjugate, subentropy_conjugate, subentropy_conjugate]
  constructor
  · rw [traceDistance_comm]
    change traceDistance (diagonal _) (diagonal _) = _
    rw [diagonal_traceDistance]
    change (∑ i, |extremalVector m δ (e i) - extremalVector m 0 (e i)|) / 2 = _
    rw [e.sum_comp (fun j ↦ |extremalVector m δ j - extremalVector m 0 j|)]
    exact extremal_totalVariation m hδ
  · change classicalSubentropy (extremalVector m δ ∘ e) -
      classicalSubentropy (extremalVector m 0 ∘ e) = _
    rw [classical_subentropy_reindex, classical_subentropy_reindex]
    change phi m δ - phi m 0 = _
    rw [phi_zero, sub_zero]

/-- The complete equality classification at every interior radius, up to exchange. -/
theorem quantum_modulus_interior_eq_iff (hn : Fintype.card D = m + 2) {δ : ℝ}
    (h0 : 0 < δ) (hu : δ < uniformError m) {R S : Matrix D D ℂ}
    (hR : R.PosSemidef) (hrt : R.trace = 1) (hS : S.PosSemidef) (hst : S.trace = 1) :
    (traceDistance R S ≤ δ ∧ |matrixSubentropy R - matrixSubentropy S| =
      sSup (quantumDifferences D δ)) ↔
      (R.rank = 1 ∧ S = extremalMatrix m δ R) ∨ (S.rank = 1 ∧ R = extremalMatrix m δ S) := by
  rw [quantum_modulus_supremum m hn h0.le, modulus, min_eq_left hu.le]
  have hpos := phi_pos m h0 hu.le
  constructor
  · rintro ⟨hd, hg⟩
    rcases le_total (matrixSubentropy R) (matrixSubentropy S) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at hg
      exact Or.inl (interior_necessity hn h0 hu hR hrt hS hst hd hg)
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hg
      exact Or.inr (interior_necessity hn h0 hu hS hst hR hrt
        ((traceDistance_comm S R).le.trans hd) hg)
  · rintro (⟨hr, hs⟩ | ⟨hs, hr⟩)
    · obtain ⟨hd, hg⟩ := aligned_pair_values hn h0.le hR hrt hr hs
      exact ⟨hd.le, by rw [abs_sub_comm, hg, abs_of_nonneg hpos.le]⟩
    · obtain ⟨hd, hg⟩ := aligned_pair_values hn h0.le hS hst hs hr
      exact ⟨(traceDistance_comm R S).le.trans hd.le, by rw [hg, abs_of_nonneg hpos.le]⟩

end Papers.arxiv_2611_30220.SpectralContinuity
