/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalAnalysisSample
public import Papers.arxiv_2612_50207.GaussianExpectedOracleRegret
public import Papers.arxiv_2612_50207.HermitianEigenvalueContinuity
import Mathlib.Tactic

/-! # Measurability of posterior spectral events -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory Module WithLp
open scoped Matrix.Norms.L2Operator

/-- The two smallest eigenvalues of the posterior matrix are measurable functions of the rows. -/
theorem measurable_sphericalPosteriorLowEigenvalues (n p q : ℕ) (ρ : ℝ) :
    Measurable (sphericalPosteriorLowEigenvalues n p q ρ) := by
  let S := fun d : SphericalSample n p q ↦ empiricalGram (fun i ↦ (d i).ofLp)
  let γx := ((p+1 : ℕ) : ℝ) / n
  let γy := ((q+1 : ℕ) : ℝ) / n
  let K := fun d ↦ posteriorOracleMatrix (S d) γx γy ρ
  have hK d : (K d).IsHermitian := posteriorOracleMatrix_isHermitian _
    (empiricalGram_posSemidef _).isHermitian _ _ _
  have hs : Continuous S := by
    apply continuous_matrix
    intro a b
    change Continuous (fun d : SphericalSample n p q ↦ (n : ℝ)⁻¹ * ∑ i, d i a * d i b)
    fun_prop
  have hM : Continuous (fun A : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ ↦
      posteriorOracleMatrix A γx γy ρ) := by
    apply continuous_matrix
    rintro (i|i) (j|j)
    all_goals dsimp [posteriorOracleMatrix, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
    all_goals fun_prop
  have hm : Continuous (fun d ↦ (⟨K d,hK d⟩ : {A // A.IsHermitian})) :=
    (hM.comp hs).subtype_mk _
  exact ((continuous_orderedHermitianEigenvalue _).comp hm).measurable.prodMk
    (((continuous_orderedHermitianEigenvalue _).comp hm).measurable)

theorem measurableSet_spherical_lowEigenvalues_le (n p q : ℕ) (ρ s : ℝ) (c : Bool) :
    MeasurableSet {d : SphericalSample n p q |
      (sphericalPosteriorLowEigenvalues n p q ρ (sphericalAnalysisSample c d)).1 ≤ s} :=
  measurableSet_le ((measurable_sphericalPosteriorLowEigenvalues n p q ρ).fst.comp
    (measurable_sphericalAnalysisSample n p q c)) measurable_const

end Papers.arxiv_2612_50207
