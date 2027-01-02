/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianCenteringContrast
public import Papers.arxiv_2612_50207.RidgePencilScaling
public import Papers.arxiv_2612_50207.MeasurablePosteriorRegret
public import Papers.arxiv_2612_50207.SphericalAnalysisSample
import Mathlib.Tactic

/-! # Centering and the covariance divisor at the oracle penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp

/-- The difference of the two largest signed roots at the oracle penalties. -/
noncomputable def sphericalOracleFitGap (n p q : ℕ) (ρ : ℝ)
    (d : SphericalSample n p q) :=
  leadingRidgeGap (by simp; omega : 2 ≤ Fintype.card (Fin (p+1) ⊕ Fin (q+1)))
    (oracleRidgePenalty (((p+1 : ℕ) : ℝ)/n) ρ) (oracleRidgePenalty (((q+1 : ℕ) : ℝ)/n) ρ)
    (empiricalGram (fun i ↦ (d i).ofLp))

variable {m p q : ℕ} {O : Matrix (Fin (m+1)) (Fin m) ℝ} {ρ : ℝ}
local notation "G[" d "]" => empiricalGram (fun i ↦ WithLp.ofLp (d i))
local notation "pen[" a "," n "]" => oracleRidgePenalty (((a+1 : ℕ) : ℝ)/(n : ℕ)) ρ
local notation "cₘ" => ((m : ℝ)/(m+1 : ℕ))

/-- Changing the divisor from m to m+1 scales the Gram and each oracle penalty
by the same factor. -/
theorem IsCenteringContrast.oracle_gram_penalty_scale (hO : IsCenteringContrast O)
    (hm : 0 < m) (d : SphericalSample (m+1) p q) :
    G[sphericalAnalysisSample true d] = cₘ • G[contrastRows O d] ∧
    ∀ a : ℕ, pen[a,m+1] = cₘ * pen[a,m] := by
  refine ⟨hO.empiricalGram_eq hm (fun i ↦ (d i).ofLp), ?_⟩
  intro a
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold oracleRidgePenalty
  field_simp [h]

private theorem penalty_pos (hm : 0 < m) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (a : ℕ) :
    0 < pen[a,m] := by
  have hr : 0 < 1-ρ^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))
  unfold oracleRidgePenalty
  positivity

/-- Every selected contrast direction can be realized in one ordered basis of the
centered pencil. This includes all the directions within a repeated eigenspace. -/
theorem IsCenteringContrast.exists_centered_oracle_basis (hO : IsCenteringContrast O)
    (d : SphericalSample (m+1) p q) (hm : 0 < m) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    let S := G[sphericalAnalysisSample true d]
    let T := G[contrastRows O d]
    ∃ F : OrderedPencilBasis (ridgeCrossMatrix S)
      (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ pen[p,m+1] pen[q,m+1]),
      (∀ j, F.root j = selectedRidgeRoot pen[p,m] pen[q,m] j T) ∧
      ∀ j, F.basis j = (Real.sqrt cₘ)⁻¹ • selectedRidgeDirection pen[p,m] pen[q,m] j T := by
  intro S T
  obtain ⟨hg, hpen⟩ := hO.oracle_gram_penalty_scale (ρ := ρ) hm d
  change S = cₘ • T at hg
  rw [hg, hpen p, hpen q]
  exact exists_scaled_ridgeBasis T (empiricalGram_posSemidef _)
    (penalty_pos hm hρ hρ₁ p) (penalty_pos hm hρ hρ₁ q) (by positivity)

/-- For a simple leading root the two measurable selectors give the same direction
up to the sign and normalization of the common ridge eigenvector. -/
theorem IsCenteringContrast.spherical_oracle_direction_centered_of_gap
    (hO : IsCenteringContrast O) (d : SphericalSample (m+1) p q)
    (hm : 0 < m) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hgap : 0 < sphericalOracleFitGap m p q ρ (contrastRows O d)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      sphericalOracleDirection (m+1) p q ρ (sphericalAnalysisSample true d) =
        (s*(Real.sqrt cₘ)⁻¹) • sphericalOracleDirection m p q ρ (contrastRows O d) := by
  obtain ⟨hg, hpen⟩ := hO.oracle_gram_penalty_scale (ρ := ρ) hm d
  unfold sphericalOracleDirection
  rw [hg, hpen p, hpen q]
  exact selectedRidgeDirection_smul_of_gap _ (empiricalGram_posSemidef _)
    (by simp; omega) (penalty_pos hm hρ hρ₁ p) (penalty_pos hm hρ hρ₁ q) (by positivity) hgap

end Papers.arxiv_2612_50207
