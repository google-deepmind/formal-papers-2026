/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedInverseProjected
public import Papers.arxiv_2612_50207.WeightedTraceGaussian
public import Papers.arxiv_2612_50207.PosteriorOverlapWeights
import Mathlib.Tactic

/-! # Posterior second and fourth moments of the fitted overlaps -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory NormedSpace WithLp
open scoped RealInnerProductSpace

variable {p q : ℕ}
local notation "I" => Fin (p+1)
local notation "J" => Fin (q+1)
local notation "E" => EuclideanSpace ℝ I
local notation "F" => EuclideanSpace ℝ J
local notation "Mat" => Matrix (I ⊕ J) (I ⊕ J) ℝ
local notation "Θ" => SphericalParameters p q

/-- The squared overlaps of a population pair with the normalized blocks of the least mode. -/
noncomputable def sphericalPosteriorSquaredOverlaps (n p q : ℕ) (ρ : ℝ)
    (d : SphericalSample n p q) (θ : SphericalParameters p q) : ℝ × ℝ :=
  let hK := posteriorTraceDataMatrix_hermitian n p q ρ d
  let i := posteriorLeastModeIndex (Fin (p+1) ⊕ Fin (q+1)) (by simp; omega)
  let w := (hK.eigenvectorBasis i).ofLp
  let a := normalize (toLp 2 (w ∘ Sum.inl))
  let b := normalize (toLp 2 (w ∘ Sum.inr))
  (⟪a,θ.1.val⟫ ^ 2, ⟪b,θ.2.val⟫ ^ 2)

/-- With the data held fixed both squared overlaps are continuous in the population pair. -/
theorem continuous_sphericalPosteriorSquaredOverlaps (n p q : ℕ) (ρ : ℝ)
    (d : SphericalSample n p q) : Continuous (sphericalPosteriorSquaredOverlaps n p q ρ d) := by
  unfold sphericalPosteriorSquaredOverlaps
  fun_prop

/-- The posterior mean squared deviations of the two squared overlaps for the least mode. -/
noncomputable def sphericalPosteriorOverlapDeviations (n p q : ℕ) (ρ : ℝ)
    (d : SphericalSample n p q) (μ : Measure (SphericalParameters p q)) (X Y : ℝ) : ℝ × ℝ :=
  let O := sphericalPosteriorSquaredOverlaps n p q ρ d
  ((∫ θ, ((O θ).1 - X) ^ 2 ∂μ), ∫ θ, ((O θ).2 - Y) ^ 2 ∂μ)

/-- Both posterior mean squared deviations are nonnegative for every data set. -/
theorem sphericalPosteriorOverlapDeviations_nonneg (n p q : ℕ) (ρ : ℝ)
    (d : SphericalSample n p q) (μ : Measure (SphericalParameters p q)) (X Y : ℝ) :
    0 ≤ (sphericalPosteriorOverlapDeviations n p q ρ d μ X Y).1 ∧
    0 ≤ (sphericalPosteriorOverlapDeviations n p q ρ d μ X Y).2 :=
  ⟨integral_nonneg fun _ ↦ sq_nonneg _, integral_nonneg fun _ ↦ sq_nonneg _⟩

private theorem moment_bound (μ : Measure Θ) [IsProbabilityMeasure μ] (O : Θ → ℝ)
    (hO : Continuous O) (h01 : ∀ θ, O θ ∈ Set.Icc (0:ℝ) 1)
    {x t e₀ e₁ C : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (h₀ : (∫ θ, 1 - O θ ∂μ) = t + e₀) (h₁ : (∫ θ, O θ * (1 - O θ) ∂μ) =
      t * (∫ θ, O θ ∂μ) + e₁) (he₀ : |e₀| ≤ C) (he₁ : |e₁| ≤ C) :
    (∫ θ, (O θ-x)^2 ∂μ) ≤ |t-(1-x)| + 2*C := by
  let m := ∫ θ, O θ ∂μ
  let s := ∫ θ, O θ ^ 2 ∂μ
  have hi : Integrable O μ := hO.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi₂ : Integrable (fun θ ↦ O θ ^ 2) μ :=
    (hO.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmean : m ∈ Set.Icc (0:ℝ) 1 :=
    ⟨integral_nonneg fun θ ↦ (h01 θ).1, by
      simpa using integral_mono hi (integrable_const (1:ℝ)) (fun θ ↦ (h01 θ).2)⟩
  rw [integral_sub (integrable_const (1:ℝ)) hi] at h₀
  simp only [integral_const, probReal_univ, one_smul] at h₀
  have hf : (fun θ ↦ O θ * (1-O θ)) = (fun θ ↦ O θ - O θ ^ 2) := by funext θ; ring
  rw [hf, integral_sub hi hi₂] at h₁
  change 1 - m = t + e₀ at h₀
  change m - s = t*m + e₁ at h₁
  have hm : |m - x| ≤ 1 := abs_le.mpr ⟨by linarith [hmean.1,hx.2],by linarith [hmean.2,hx.1]⟩
  have heq : (∫ θ, (O θ-x)^2 ∂μ) = s - (2*x)*m + x^2 := by
    have hf' : (fun θ ↦ (O θ-x)^2) = (fun θ ↦ O θ^2 - (2*x)*O θ + x^2) := by funext θ; ring
    have hi' : Integrable (fun θ ↦ O θ ^ 2 - (2*x)*O θ) μ := hi₂.sub (hi.const_mul (2*x))
    rw [hf', integral_add hi' (integrable_const (x^2)),
      integral_sub hi₂ (hi.const_mul (2*x)), integral_const_mul]
    simp [m,s]
  have hx' : |x| ≤ 1 := by simpa only [abs_of_nonneg hx.1] using hx.2
  have hr : s - (2*x)*m + x^2 = -((t-(1-x))*(m-x)) + x*e₀ - e₁ := by
    nlinarith only [h₁, congrArg (fun z : ℝ ↦ x*z) h₀]
  have ha : |(t-(1-x))*(m-x)| ≤ |t-(1-x)| := by
    simpa only [abs_mul,mul_one] using (mul_le_mul_of_nonneg_left hm (abs_nonneg (t-(1-x))))
  have hb : |x*e₀| ≤ C := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hx' (abs_nonneg _)).trans (by simpa using he₀)
  rw [heq, hr]
  linarith only [(abs_le.mp ha).1, (abs_le.mp hb).2, (abs_le.mp he₁).1]

private theorem moment_bound_of_weighted_trace (μ : Measure Θ) [IsProbabilityMeasure μ]
    (S : Mat) (ρ : ℝ) (n : ℕ) (P G : Mat) (O : Θ → ℝ) (g : E × F → ℝ)
    (hg : ∀ θ : Θ, g (θ.1.val,θ.2.val) = O θ) (hO : Continuous O)
    (h01 : ∀ θ, O θ ∈ Set.Icc (0:ℝ) 1) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (c : ℝ)
    (hone : WeightedOverlapTraceBound μ S ρ n (fun _ ↦ 1) P G O c 1 2)
    (hw : WeightedOverlapTraceBound μ S ρ n g P G O c 1 2) :
    (∫ θ, (O θ-x)^2 ∂μ) ≤ |(P*G).trace/n-(1-x)| +
      2 * c⁻¹ * ((2+Real.sqrt 2*2)/n+Real.sqrt 2*posteriorRadialMeanNorm μ S ρ) := by
  obtain ⟨he₀,hb₀⟩ := hone
  obtain ⟨he₁,hb₁⟩ := hw
  simp only [one_mul, integral_const, probReal_univ, one_smul, mul_one] at he₀
  simp only [hg] at he₁
  rw [mul_assoc (2:ℝ)]
  exact moment_bound μ O hO h01 hx he₀ he₁ (by simpa only [mul_one] using hb₀)
    (by simpa only [mul_one] using hb₁)

private theorem norm_normalize_le_one_aux {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (z : V) : ‖normalize z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · exact (norm_normalize hz).le

/-- The posterior squared deviations on the gap event are bounded by the error in the two
projected inverse traces plus the errors in the constant and squared-overlap trace equations. -/
theorem posteriorOverlapDeviations_bound (n p q : ℕ) (ρ : ℝ) (d : SphericalSample n p q)
    (μ : Measure (SphericalParameters p q)) [IsProbabilityMeasure μ] (X Y : ℝ) {c : ℝ}
    (hc : 0 < c) (hX : X ∈ Set.Icc (0:ℝ) 1) (hY : Y ∈ Set.Icc (0:ℝ) 1)
    (hgap : c ≤ (sphericalPosteriorLowEigenvalues n p q ρ d).2)
    (hEst : PosteriorWeightedOverlapEstimates p q μ (empiricalGram (fun i ↦ (d i).ofLp)) ρ n) :
    max (sphericalPosteriorOverlapDeviations n p q ρ d μ X Y).1
      (sphericalPosteriorOverlapDeviations n p q ρ d μ X Y).2 ≤
      dist (sphericalProjectedInverseTraces n p q ρ d) (1-X,1-Y) +
        2 * c⁻¹ * ((2+Real.sqrt 2*2)/n+
          Real.sqrt 2*posteriorRadialMeanNorm μ (empiricalGram (fun i ↦ (d i).ofLp)) ρ) := by
  let S := empiricalGram (fun i ↦ (d i).ofLp)
  let hK := posteriorTraceDataMatrix_hermitian n p q ρ d
  let dim : 2 ≤ Fintype.card (Fin (p+1) ⊕ Fin (q+1)) := by simp; omega
  let i := posteriorLeastModeIndex (Fin (p+1) ⊕ Fin (q+1)) dim
  let w := (hK.eigenvectorBasis i).ofLp
  let a := normalize (toLp 2 (w ∘ Sum.inl))
  let b := normalize (toLp 2 (w ∘ Sum.inr))
  let O := sphericalPosteriorSquaredOverlaps n p q ρ d
  let G := posteriorReducedInverse hK i
  let P := posteriorTraceProjectionX (q := q) a
  let Q := posteriorTraceProjectionY (p := p) b
  have ⟨h1,h1M,h1L⟩ := posteriorOverlapWeightOne_bounds p q
  have h₀ := (hEst _ h1 1 2 h1M fun θ ↦ (h1L θ).trans (by norm_num)).least_mode hK dim hc hgap
  have ⟨ha,haM,haL⟩ := posteriorOverlapWeightX_bounds p q a (norm_normalize_le_one_aux _)
  have ⟨hb,hbM,hbL⟩ := posteriorOverlapWeightY_bounds p q b (norm_normalize_le_one_aux _)
  have hA := (hEst _ ha 1 2 haM haL).least_mode hK dim hc hgap
  have hB := (hEst _ hb 1 2 hbM hbL).least_mode hK dim hc hgap
  have hcont := continuous_sphericalPosteriorSquaredOverlaps n p q ρ d
  have hₓ := moment_bound_of_weighted_trace μ S ρ n P G (fun θ ↦ (O θ).1) _
    (fun _ ↦ rfl) hcont.fst (fun θ ↦ ⟨sq_nonneg _, (le_abs_self _).trans (haM θ)⟩)
    X hX c h₀.1 hA.1
  have hᵧ := moment_bound_of_weighted_trace μ S ρ n Q G (fun θ ↦ (O θ).2) _
    (fun _ ↦ rfl) hcont.snd (fun θ ↦ ⟨sq_nonneg _, (le_abs_self _).trans (hbM θ)⟩)
    Y hY c h₀.2 hB.2
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (hₓ.trans (add_le_add (le_max_left _ _) le_rfl))
    (hᵧ.trans (add_le_add (le_max_right _ _) le_rfl))

end Papers.arxiv_2612_50207
