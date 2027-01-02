/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSchurDerivative
public import Papers.arxiv_2612_50207.SignedSchurIncrement
import Mathlib.Tactic

/-! # Uniform Schur increments on the derivative event (Proposition C.2) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

/-- On every outcome of the Gaussian derivative event, all increments above a
positive cutoff obey the same two slope bounds, for both centering conventions
and every second-view matrix. The probability bound uses the same constant C. -/
theorem gaussian_signedSampleSchur_increment_uniform {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n))) (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 1) (P n))
    {γ a x₀ y₀ : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 γ))
    (x y : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hy₀ : 0 < y₀) :
    let M := (gaussianDesignBound (γ+1) 1)^2
    let C := x₀+1 + (1+(a^2)⁻¹)*M
    let H := fun n (ω : Ω n) (c : Bool) (Y : Matrix (Fin n) (Fin (q n)) ℝ) ↦
      signedSampleSchur n (ccaAnalysisRows (R n) 0 c ω) Y (x n) (y n)
    let D := fun n ↦ {ω : Ω n | ∀ c Y t, a ≤ t →
      x n • 1 ≤ deriv (H n ω c Y) t ∧ deriv (H n ω c Y) t ≤ C • 1}
    let I := fun n ↦ {ω : Ω n | ∀ c Y u v, a ≤ u → u ≤ v →
      let Δ := H n ω c Y v - H n ω c Y u
      (x n*(v-u)) • 1 ≤ Δ ∧ Δ ≤ (C*(v-u)) • 1}
    (∀ n, D n ⊆ I n) ∧
      (∀ᶠ n in atTop, (P n).real (I n)ᶜ ≤ Real.exp (-(n:ℝ))) ∧
      Tendsto (fun n ↦ (P n).real (I n)) atTop (𝓝 1) := by
  intro M C H D I
  have onEvent (n : ℕ) : D n ⊆ I n := by
    intro ω hω c Y u v hu huv
    exact signedSampleSchur_increment_of_deriv_bounds n (ccaAnalysisRows (R n) 0 c ω)
      Y (x n) (y n) ha (hω c Y) hu huv
  have previous : (∀ᶠ n in atTop, (P n).real (D n)ᶜ ≤ Real.exp (-(n:ℝ))) ∧
      Tendsto (fun n ↦ (P n).real (D n)) atTop (𝓝 1) := by
    simpa only [show 2*a/2 = a by ring] using
      gaussian_signedSampleSchur_deriv_uniform (q := q) (t₀ := 2*a) P R hi hl hγ
        (by positivity) hp x y hx hy hy₀
  refine ⟨onEvent, ?_, ?_⟩
  · filter_upwards [previous.1] with n hn
    exact (measureReal_mono (compl_subset_compl.mpr (onEvent n)) (measure_ne_top _ _)).trans hn
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le previous.2 tendsto_const_nhds
      (fun n ↦ measureReal_mono (onEvent n) (measure_ne_top _ _)) (fun _ ↦ measureReal_le_one)

end Papers.arxiv_2612_50207
