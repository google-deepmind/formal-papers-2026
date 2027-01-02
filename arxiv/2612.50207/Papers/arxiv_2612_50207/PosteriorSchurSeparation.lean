/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurTriangularFactor
public import Papers.arxiv_2612_50207.RankOneSchurBlock
public import Papers.arxiv_2612_50207.SchurCongruenceGap
public import Papers.arxiv_2612_50207.SchurEigenvalueLimit
public import Papers.arxiv_2612_50207.SignalSchurNormLimit
public import Papers.arxiv_2612_50207.SchurOrthogonalCoordinates
public import Papers.arxiv_2612_50207.GaussianExpectedOracleRegret
public import Papers.arxiv_2612_50207.SphericalRestoredPencil
import Mathlib.Tactic

/-! # Separation of the least posterior eigenvalue after restoring the signal coordinates -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Filter MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- Replacing the empirical Schur complement by a positive semidefinite matrix of
rank one leaves exactly one small eigenvalue. The error is the norm of the change
in the two-dimensional block. -/
theorem low_eigenvalues_of_rankOne_schur {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ) (hK : K.IsHermitian) (M : Two)
    (hM : M.PosSemidef) (hrank : M.rank = 1) {b C : ℝ} (hb : 0 < b)
    (hB : b • 1 ≤ K.toBlocks₂₂) (hC : ‖K.toBlocks₁₂‖ ≤ C) :
    let N := Fintype.card (Fin 2 ⊕ ι)
    let dim : 2 ≤ N := by simp [N]
    let ε := ‖signalSchurComplement K - M‖
    |hK.eigenvalues₀ ⟨N-1, by omega⟩| ≤ ε ∧
      min b M.trace / (1 + C / b)^2 - ε ≤ hK.eigenvalues₀ ⟨N-2, by omega⟩ := by
  have dim : 2 ≤ Fintype.card (Fin 2 ⊕ ι) := by simp
  obtain ⟨ht,hD,u,hu,hker,hgap⟩ := rankOne_block_kernel_gap M K.toBlocks₂₂ b hM hrank hb hB
  obtain ⟨hL,hInv,hErr⟩ := signalSchurFactor_comparison K hK M hb hB hC
  have hC₀ := (norm_nonneg K.toBlocks₁₂).trans hC
  exact schur_congruence_low_eigenvalues K _ _ hK hD dim (by positivity)
    (le_min hb.le ht.le) hL hInv hErr u hu hker hgap

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "I[" p "," q "]" => (Fin (p+1) ⊕ Fin (q+1))

/-- The posterior matrix in an orthogonal frame with the two signal coordinates first. -/
noncomputable def sphericalPosteriorSignalBlocks (n p q : ℕ) (ρ : ℝ)
    (d : SphericalSample n p q) (U : Matrix I[p,q] I[p,q] ℝ) :=
  let S := empiricalGram (fun i ↦ (d i).ofLp)
  let K := posteriorOracleMatrix S (((p+1 : ℕ) : ℝ) / n) (((q+1 : ℕ) : ℝ) / n) ρ
  let e := SphericalDesign.order p q
  (Uᵀ * K * U).submatrix e e

/-- The isolated eigenvalue conclusion of Appendix A.1. The hypotheses concern only
the bulk, the coupling, and the two-dimensional Schur complement in signal coordinates.
The eigenvalues in the conclusion are those of the original posterior matrix. -/
theorem spherical_posterior_gap_of_rankOne_schur (p q : ℕ → ℕ) (ρ : ℝ)
    (P : ∀ n, Measure (Ω n)) (data : ∀ n, Ω n → SphericalSample n (p n) (q n))
    (U : ∀ n, Ω n → Matrix I[p n,q n] I[p n,q n] ℝ)
    (hU : ∀ n ω, (U n ω)ᵀ * U n ω = 1)
    (M : Two) (hM : M.PosSemidef) (hrank : M.rank = 1)
    {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C) :
    let B := fun n ω ↦ sphericalPosteriorSignalBlocks n (p n) (q n) ρ (data n ω) (U n ω)
    let κ := fun n ω ↦ sphericalPosteriorLowEigenvalues n (p n) (q n) ρ (data n ω)
    (∀ i j, TendsToZeroInProbability P
      (fun n ω ↦ signalSchurComplement (B n ω) i j - M i j)) →
    Tendsto (fun n ↦ P n {ω | b • 1 ≤ (B n ω).toBlocks₂₂ ∧ ‖(B n ω).toBlocks₁₂‖ ≤ C}ᶜ)
      atTop (𝓝 0) →
    let m := min b M.trace / (1 + C / b)^2
    0 < m ∧ TendsToZeroInProbability P (fun n ω ↦ (κ n ω).1) ∧
      ∀ g < m, Tendsto (fun n ↦ P n {ω | (κ n ω).2 - (κ n ω).1 < g}) atTop (𝓝 0) := by
  intro B κ hentries hgood
  have herr := signalSchurNormLimit_of_entries P (fun n ω ↦ signalSchurComplement (B n ω)) M hentries
  let m := min b M.trace / (1 + C / b)^2
  have hm : 0 < m := div_pos (lt_min hb (rankOne_two_eigenvalues M hM hrank).1) (by positivity)
  have h := schur_eigenvalue_limits_of_comparison P
    (fun n ω ↦ ‖signalSchurComplement (B n ω) - M‖)
    (fun n ω ↦ (κ n ω).1) (fun n ω ↦ (κ n ω).2)
    (fun n ↦ {ω | b • 1 ≤ (B n ω).toBlocks₂₂ ∧ ‖(B n ω).toBlocks₁₂‖ ≤ C})
    (A := 1) (m := m) zero_lt_one herr hgood (by
      intro n ω hω
      let Z := fun i ↦ ((data n ω) i).ofLp
      let S := empiricalGram Z
      let γx := (((p n+1 : ℕ) : ℝ) / n)
      let γy := (((q n+1 : ℕ) : ℝ) / n)
      let K := posteriorOracleMatrix S γx γy ρ
      let hK := posteriorOracleMatrix_isHermitian S (empiricalGram_posSemidef Z).isHermitian γx γy ρ
      let e := SphericalDesign.order (p n) (q n)
      let hT := orthogonalCoordinates_isHermitian K (U n ω) hK e
      have hv := low_eigenvalues_of_rankOne_schur (B n ω) hT M hM hrank hb hω.1 hω.2
      have hc := Fintype.card_congr e
      have dim : 2 ≤ Fintype.card I[p n,q n] := by simp; omega
      let N := Fintype.card I[p n,q n]
      let N' := Fintype.card (Fin 2 ⊕ (Fin (p n) ⊕ Fin (q n)))
      have hcard : N' = N := hc
      have hd : 2 ≤ N := dim
      have h₁ := eigenvalues₀_orthogonalCoordinates K (U n ω) hK (hU n ω) e
        ⟨N'-1, by change N' - 1 < N'; omega⟩ ⟨N-1, by change N - 1 < N; omega⟩ (by dsimp; omega)
      have h₂ := eigenvalues₀_orthogonalCoordinates K (U n ω) hK (hU n ω) e
        ⟨N'-2, by change N' - 2 < N'; omega⟩ ⟨N-2, by change N - 2 < N; omega⟩ (by dsimp; omega)
      obtain ⟨hlo,hhi⟩ := hv
      simp only [one_mul]
      exact ⟨(congrArg abs h₁.symm).le.trans hlo, hhi.trans h₂.le⟩)
  exact ⟨hm,h⟩

end Papers.arxiv_2612_50207
