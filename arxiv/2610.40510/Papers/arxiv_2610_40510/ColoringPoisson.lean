module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorBethe
public import Papers.arxiv_2610_40510.ColorPoissonOrder
public import Papers.arxiv_2610_40510.PottsColoringVariational
import Mathlib.Tactic.Linarith

/-!
# Lemma 4.29, the Poisson-degree coloring variational bound

The direct vertex and edge estimates give the upper bound at an explicit
endpoint. Convexity in the degree extends the Poisson bound down to zero.
The point mass at the uniform message attains the maximum.
-/

public section
namespace Papers.arxiv_2610_40510

open Filter MeasureTheory ProbabilityTheory Set ColorEntropy
open scoped Topology

variable {q : ℕ}

private lemma coloring_poisson_nonpos (h : Large q) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r < endpoint q) {ν : Law q}
    (hν : ν ∈ CavityMessageDist (fun a => ((pottsKernel 3 q).π (0 : ℂ) a).re)) :
    (∫ k : ℕ, betheFunctionalInt (pottsKernel 3 q) k 0 ν ∂poissonMeasure r.toNNReal) ≤ 0 := by
  have hν' : ν ∈ CavityMessageDist (fun a => ((pottsKernel 3 q).π ((0 : ℝ) : ℂ) a).re) := by
    simpa only [Complex.ofReal_zero] using hν
  obtain ⟨hc, h0, _⟩ := coloring_betheFunctional_convexOn 3 h.two hν'
  have hb := balanced_of_mem h.two hν
  have hi (u : ℝ) : Integrable (fun k : ℕ => betheFunctional (pottsKernel 3 q) k 0 ν)
      (poissonMeasure u.toNNReal) := by
    simpa only [betheFunctional_natCast] using integrable_bethe h.two hb 3 u
  have he : (∫ k : ℕ, betheFunctional (pottsKernel 3 q) k 0 ν
      ∂poissonMeasure (endpoint q).toNNReal) ≤ 0 := by
    simpa only [betheFunctional_natCast] using endpoint_bound h hb 3
  simpa only [betheFunctional_natCast] using poisson_compare hc h0 hr hr' hi he

private lemma coloring_poisson_attained (hq : 2 ≤ q) (r : ℝ) :
    ∃ ν ∈ CavityMessageDist (fun a => ((pottsKernel 3 q).π (0 : ℂ) a).re),
      (∫ k : ℕ, betheFunctionalInt (pottsKernel 3 q) k 0 ν ∂poissonMeasure r.toNNReal) = 0 := by
  obtain ⟨hp, _, hpos, hsum, _⟩ := Interpolation.pottsKernel_real_props 3 hq (le_refl (0 : ℝ))
  let π : Simplex (Fin q) := ⟨fun a => ((pottsKernel 3 q).π ((0 : ℝ) : ℂ) a).re,
    fun a => (hpos a).le, hsum⟩
  refine ⟨diracMessageDist π, ?_, ?_⟩
  · simpa only [π, Complex.ofReal_zero] using diracMessageDist_mem π
  have he (k : ℕ) : betheFunctionalInt (pottsKernel 3 q) k 0 (diracMessageDist π) = 0 := by
    rw [← betheFunctional_natCast]
    exact betheFunctional_dirac _ hp hpos hsum _
  simp only [he, integral_zero]

/-- **Lemma 4.29**. For every sufficiently large number of colors and all degrees
in the stated interval the maximum Poisson-averaged Bethe functional equals zero. -/
theorem coloring_poisson_bethe :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ q : ℕ in atTop, ∀ r : ℝ, 3 ≤ r →
        r < (2 * (q : ℝ) - 1) * Real.log (q : ℝ) - 2 * Real.log 2 + ε q →
        IsGreatest ((fun ν => ∫ k : ℕ, betheFunctionalInt (pottsKernel 3 q) k 0 ν
          ∂poissonMeasure r.toNNReal) ''
            CavityMessageDist (fun a => ((pottsKernel 3 q).π (0 : ℂ) a).re)) 0 := by
  refine ⟨correction, correction_limit, ?_⟩
  filter_upwards [eventually_large] with q h
  intro r hr hr'
  refine ⟨coloring_poisson_attained h.two r, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  exact coloring_poisson_nonpos h (by linarith) hr' hν

end Papers.arxiv_2610_40510
