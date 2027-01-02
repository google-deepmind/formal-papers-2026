/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.HermitianRidgeEigenvalues
public import Papers.arxiv_2612_50207.RidgeHatGramIdentity
public import Papers.arxiv_2612_50207.RidgeHatSpectrumContinuity
public import Papers.arxiv_2612_50207.StrongSignalSeparation
import Mathlib.Tactic

/-! # Eigenvalues of the ridge hat matrix in observation coordinates -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Set
open scoped MatrixOrder

/-- The eigenvalues of the observation Gram matrix `YYᵀ/n`. The divisor is independent
of the number of rows, as when the centered observations are expressed in contrasts. -/
noncomputable def rowGramSpectrum {r q : ℕ} (n : ℕ) (Y : Matrix (Fin r) (Fin q) ℝ) :
    Fin r → ℝ :=
  (rowGram_posSemidef n Y).isHermitian.eigenvalues

/-- The spectral formula at every index, for an arbitrary number of rows and a positive
divisor. The same indexing is used on both sides, including at repeated eigenvalues. -/
theorem ridgeHatMatrix_eigenvalues_eq {r q n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y)
    (Y : Matrix (Fin r) (Fin q) ℝ) (i : Fin r) :
    (Matrix.nonneg_iff_posSemidef.mp (ridgeHatMatrix_nonneg_le_one n Y hn hy).1).isHermitian.eigenvalues i =
      rowGramSpectrum n Y i / (rowGramSpectrum n Y i + y) :=
  hermitian_ridge_eigenvalues
    (Matrix.nonneg_iff_posSemidef.mp (ridgeHatMatrix_nonneg_le_one n Y hn hy).1).isHermitian
    (rowGram_posSemidef n Y) hy
    (ridgeHatMatrix_mul_add_rowGram hn hy Y) i

/-- Eigenvalues of the hat matrix used in the finite conditional edge equations. -/
theorem ridgeHatSpectrum_eq_rowGram {n q : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y)
    (Y : Matrix (Fin n) (Fin q) ℝ) (i : Fin n) :
    ridgeHatSpectrum hn y hy Y i = rowGramSpectrum n Y i / (rowGramSpectrum n Y i + y) :=
  ridgeHatMatrix_eigenvalues_eq hn hy Y i

/-- Each nonnegative Gram eigenvalue and its ridge transform occur at exactly the
same indices. Taking `s = 0` gives the full zero multiplicity. -/
theorem ridgeHatSpectrum_eq_iff {n q : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y)
    (Y : Matrix (Fin n) (Fin q) ℝ) (i : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    ridgeHatSpectrum hn y hy Y i = s/(s+y) ↔ rowGramSpectrum n Y i = s := by
  rw [ridgeHatSpectrum_eq_rowGram hn hy]
  constructor
  · intro heq
    have hnon : 0 ≤ rowGramSpectrum n Y i := (rowGram_posSemidef n Y).eigenvalues_nonneg i
    have hpos := add_pos_of_nonneg_of_pos hnon hy
    have hm := (div_eq_div_iff hpos.ne' (add_pos_of_nonneg_of_pos hs hy).ne').mp heq
    apply mul_right_cancel₀ hy.ne'
    linarith only [hm]
  · intro heq
    rw [heq]

/-- For either centering the same transform uses the eigenvalues of the analyzed
second-view Gram matrix with the original divisor `n`. -/
theorem ridgeHatSpectrum_ccaAnalysisRows_eq {n q : ℕ} {Ω : Type*} (hn : 0 < n)
    {y : ℝ} (hy : 0 < y) (R : Fin n → Ω → EuclideanSpace ℝ (Fin q))
    (m : EuclideanSpace ℝ (Fin q)) (c : Bool) (ω : Ω) (i : Fin n) :
    let Y := ccaAnalysisRows R m c ω
    ridgeHatSpectrum hn y hy Y i = rowGramSpectrum n Y i / (rowGramSpectrum n Y i + y) :=
  ridgeHatSpectrum_eq_rowGram hn hy _ i

/-- Every empirical spectral average is obtained by composing its test function
with the ridge transform. -/
theorem ridgeHatSpectrum_empiricalAverage {n q : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y)
    (Y : Matrix (Fin n) (Fin q) ℝ) (f : ℝ → ℝ) :
    (n : ℝ)⁻¹ * ∑ i, f (ridgeHatSpectrum hn y hy Y i) =
      (n : ℝ)⁻¹ * ∑ i, f (rowGramSpectrum n Y i / (rowGramSpectrum n Y i + y)) := by
  simp only [ridgeHatSpectrum_eq_rowGram hn hy]

/-- The largest eigenvalue transforms by the same scalar formula. -/
theorem ridgeHatSpectrum_max_eq {n q : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y)
    (Y : Matrix (Fin n) (Fin q) ℝ) :
    let S := ⨆ i, rowGramSpectrum n Y i
    (⨆ i, ridgeHatSpectrum hn y hy Y i) = S/(S+y) := by
  intro S
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨j,hj⟩ : ∃ j, rowGramSpectrum n Y j = S := exists_eq_ciSup_of_finite
  have hnon (i : Fin n) : 0 ≤ rowGramSpectrum n Y i :=
    (rowGram_posSemidef n Y).eigenvalues_nonneg i
  have hS : 0 ≤ S := hj ▸ hnon j
  apply le_antisymm
  · apply ciSup_le
    intro i
    rw [ridgeHatSpectrum_eq_rowGram hn hy]
    apply (div_le_div_iff₀ (add_pos_of_nonneg_of_pos (hnon i) hy)
      (add_pos_of_nonneg_of_pos hS hy)).mpr
    have hi : rowGramSpectrum n Y i ≤ S := le_ciSup (finite_range _).bddAbove i
    linarith only [mul_le_mul_of_nonneg_right hi hy.le]
  · have hj' := le_ciSup (finite_range (ridgeHatSpectrum hn y hy Y)).bddAbove j
    rwa [ridgeHatSpectrum_eq_rowGram hn hy, hj] at hj'

end Papers.arxiv_2612_50207
