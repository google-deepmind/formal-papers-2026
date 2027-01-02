/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WeightedTraceErrors
public import Papers.arxiv_2612_50207.WeightedTraceInverse
public import Papers.arxiv_2612_50207.WeightedTraceProjection
public import Papers.arxiv_2612_50207.GaussianWeightedPosteriorIdentity
import Mathlib.Tactic

/-! # The two weighted overlap equations on the spectral gap event in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory NormedSpace WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin (p+1)
local notation "J" => Fin (q+1)
local notation "A" => Matrix (I ⊕ J) (I ⊕ J) ℝ
local notation "E" => EuclideanSpace ℝ I
local notation "F" => EuclideanSpace ℝ J
local notation "Θ" => SphericalParameters p q
local notation "K[" S "," ρ "," n "]" =>
  posteriorOracleMatrix S (((p+1 : ℕ) : ℝ)/n) (((q+1 : ℕ) : ℝ)/n) ρ

/-- The equation for one of the two squared overlaps and its signed trace correction. -/
def WeightedOverlapTraceBound (μ : Measure Θ) (S : A) (ρ : ℝ) (n : ℕ)
    (g : E × F → ℝ) (P G : A) (overlap : Θ → ℝ) (c M L : ℝ) : Prop :=
  let err := posteriorWeightedTraceError μ S ρ n g (P*G)
  (∫ θ, g (θ.1.val, θ.2.val) * (1 - overlap θ) ∂μ) =
      ((P*G).trace / n) * (∫ θ, g (θ.1.val, θ.2.val) ∂μ) + err ∧
    |err| ≤ c⁻¹ * ((2*M + Real.sqrt 2*L)/(n : ℝ) +
      Real.sqrt 2*M*posteriorRadialMeanNorm μ S ρ)

/-- Apply the weighted posterior identity to any contraction P that kills the removed mode. -/
theorem weightedOverlapTraceBound_of_projection
    (μ : Measure (SphericalParameters p q)) [IsProbabilityMeasure μ]
    (S : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ) (ρ : ℝ) (n : ℕ)
    (g : E × F → ℝ) (M L : ℝ)
    (hg : ContDiff ℝ 1 g) (hM : ∀ θ : Θ, |g (θ.1.val,θ.2.val)| ≤ M)
    (hL : ∀ θ : Θ, ‖toLp 2 (posteriorWeightTangent g θ.1.val θ.2.val)‖ ≤ L)
    (hid : PosteriorWeightedMatrixIdentity μ S ρ n g)
    (P G : A) (w : I ⊕ J → ℝ) (overlap : Θ → ℝ) (c : ℝ)
    (hG : G * K[S,ρ,n] = 1 - vecMulVec w w) (hGn : ‖G‖ ≤ c⁻¹)
    (hP : P *ᵥ w = 0) (hPn : ‖P‖ ≤ 1)
    (hov : (P * posteriorWeightedSecondMoment μ g).trace =
      ∫ θ, g (θ.1.val,θ.2.val) * (1 - overlap θ) ∂μ) :
    WeightedOverlapTraceBound μ S ρ n g P G overlap c M L := by
  constructor
  · rw [← hov]
    exact hid.projected_trace (P*G) P (projected_reduced_inverse_mul P G _ w hG hP)
  · have h := posteriorWeightedTraceError_abs_le μ S ρ n g (P*G) M L hg hM hL
    obtain ⟨θ, _⟩ := (Filter.Eventually.of_forall (fun _ : Θ ↦ True.intro) :
      ∀ᵐ _ ∂μ, True).exists
    have hm : 0 ≤ M := (abs_nonneg _).trans (hM θ)
    have hl : 0 ≤ L := (norm_nonneg _).trans (hL θ)
    have hz : 0 ≤ posteriorRadialMeanNorm μ S ρ :=
      integral_nonneg fun _ ↦ Real.sqrt_nonneg _
    have hPG : ‖P*G‖ ≤ c⁻¹ := calc
      ‖P*G‖ ≤ ‖P‖ * ‖G‖ := norm_mul_le P G
      _ ≤ 1 * ‖G‖ := mul_le_mul_of_nonneg_right hPn (norm_nonneg G)
      _ = ‖G‖ := one_mul _
      _ ≤ c⁻¹ := hGn
    exact h.trans (mul_le_mul_of_nonneg_right hPG (by positivity))

/-- The two overlap equations with the projections formed from eigenvector i. -/
def PosteriorModeTraceBounds (μ : Measure Θ) (S : A) (ρ : ℝ) (n : ℕ)
    (g : E × F → ℝ) (M L : ℝ) (hK : K[S,ρ,n].IsHermitian) (i : I ⊕ J) (c : ℝ) : Prop :=
    let G := posteriorReducedInverse hK i
    let w := (hK.eigenvectorBasis i).ofLp
    let a := normalize (toLp 2 (w ∘ Sum.inl))
    let b := normalize (toLp 2 (w ∘ Sum.inr))
    WeightedOverlapTraceBound μ S ρ n g (posteriorTraceProjectionX a) G
      (fun θ ↦ ⟪a, θ.1.val⟫ ^ 2) c M L ∧
    WeightedOverlapTraceBound μ S ρ n g (posteriorTraceProjectionY b) G
      (fun θ ↦ ⟪b, θ.2.val⟫ ^ 2) c M L

/-- The estimates hold on each event where the complementary spectrum avoids zero. -/
def PosteriorOracleTraceBounds (μ : Measure Θ) (S : A) (ρ : ℝ) (n : ℕ)
    (g : E × F → ℝ) (M L : ℝ) : Prop :=
  ∀ (hK : K[S,ρ,n].IsHermitian) (i : I ⊕ J) (c : ℝ), 0 < c →
    (∀ j, j ≠ i → c ≤ |hK.eigenvalues j|) → PosteriorModeTraceBounds μ S ρ n g M L hK i c

/-- For the least mode used in the paper, a lower bound on the second-smallest
eigenvalue gives the two estimates. -/
theorem PosteriorOracleTraceBounds.least_mode {μ : Measure Θ} {S : A} {ρ : ℝ} {n : ℕ}
    {g : E × F → ℝ} {M L : ℝ} (h : PosteriorOracleTraceBounds μ S ρ n g M L)
    (hK : K[S,ρ,n].IsHermitian) (dim : 2 ≤ Fintype.card (I ⊕ J)) {c : ℝ} (hc : 0 < c)
    (hsecond : c ≤ hK.eigenvalues₀ ⟨Fintype.card (I ⊕ J) - 2, by omega⟩) :
    PosteriorModeTraceBounds μ S ρ n g M L hK (posteriorLeastModeIndex (I ⊕ J) dim) c :=
  h hK _ c hc (posteriorLeastModeIndex_gap hK dim hsecond)

/-- The finite-sample implication from the weighted posterior identity to both equations. -/
theorem PosteriorWeightedMatrixIdentity.oracle_trace_bounds
    {μ : Measure Θ} [IsProbabilityMeasure μ] {S : A} {ρ : ℝ} {n : ℕ} {g : E × F → ℝ}
    (hid : PosteriorWeightedMatrixIdentity μ S ρ n g) (M L : ℝ)
    (hg : ContDiff ℝ 1 g) (hM : ∀ θ : Θ, |g (θ.1.val,θ.2.val)| ≤ M)
    (hL : ∀ θ : Θ, ‖toLp 2 (posteriorWeightTangent g θ.1.val θ.2.val)‖ ≤ L) :
    PosteriorOracleTraceBounds μ S ρ n g M L := by
  intro hK i c hc hgap
  let w := (hK.eigenvectorBasis i).ofLp
  have hinv := posteriorReducedInverse_mul hK i hc hgap
  have hop : ‖posteriorReducedInverse hK i‖ ≤ c⁻¹ := by
    simpa only [one_div] using posteriorReducedInverse_norm_le hK i hc hgap
  constructor
  · exact weightedOverlapTraceBound_of_projection μ S ρ n g M L hg hM hL hid _ _ w _ c
      hinv hop (posteriorTraceProjectionX_normalize_mulVec w)
      (posteriorTraceProjectionX_normalize_norm_le (q := q) (toLp 2 (w ∘ Sum.inl)))
      (posteriorTraceProjectionX_trace μ g hg.continuous _)
  · exact weightedOverlapTraceBound_of_projection μ S ρ n g M L hg hM hL hid _ _ w _ c
      hinv hop (posteriorTraceProjectionY_normalize_mulVec w)
      (posteriorTraceProjectionY_normalize_norm_le (p := p) (toLp 2 (w ∘ Sum.inr)))
      (posteriorTraceProjectionY_trace μ g hg.continuous _)

end Papers.arxiv_2612_50207
