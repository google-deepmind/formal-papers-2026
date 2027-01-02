/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSchurIncrement
public import Papers.arxiv_2612_50207.SignedSchurEigenvalue
import Mathlib.Tactic

/-! # Uniform bounds for the ordered Schur eigenvalues in Proposition C.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped MatrixOrder Topology

/-- At positive limiting penalties, the ordered eigenvalue bounds and the bound at the
center hold on the matrix increment event for both centerings, all indices and all
second-view matrices. The center and radius can be chosen on each outcome. -/
theorem gaussian_signedSampleSchurEigenvalue_uniform {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n))) (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 1) (P n))
    {γ a x₀ y₀ : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 γ))
    (x y : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    let M := (gaussianDesignBound (γ+1) 1)^2
    let C := x₀+1 + (1+(a^2)⁻¹)*M
    let H := fun n (ω : Ω n) (c : Bool) (Y : Matrix (Fin n) (Fin (q n)) ℝ) ↦
      signedSampleSchur n (ccaAnalysisRows (R n) 0 c ω) Y (x n) (y n)
    let f := fun n (ω : Ω n) (c : Bool) (Y : Matrix (Fin n) (Fin (q n)) ℝ) ↦
      signedSampleSchurEigenvalue n (ccaAnalysisRows (R n) 0 c ω) Y (x n) (y n)
    let I := fun n ↦ {ω : Ω n | ∀ c Y u v, a ≤ u → u ≤ v →
      let Δ := H n ω c Y v - H n ω c Y u
      (x n*(v-u)) • 1 ≤ Δ ∧ Δ ≤ (C*(v-u)) • 1}
    let E := fun n ↦ {ω : Ω n | ∀ c Y (j : Fin (p n)),
      (∀ u v, a ≤ u → u ≤ v →
        let Δ := f n ω c Y v j - f n ω c Y u j
        x n*(v-u) ≤ Δ ∧ Δ ≤ C*(v-u)) ∧
      (∀ e t r, a ≤ e → a ≤ t → |t-e| ≤ r → f n ω c Y t j = 0 → |f n ω c Y e j| ≤ C*r)}
    (∀ n, 0 ≤ x n → I n ⊆ E n) ∧
      (∀ᶠ n in atTop, (P n).real (E n)ᶜ ≤ Real.exp (-(n:ℝ))) ∧
      Tendsto (fun n ↦ (P n).real (E n)) atTop (𝓝 1) := by
  intro M C H f I E
  have hC : 0 ≤ C := by dsimp [C, M]; positivity
  have onEvent (n : ℕ) (hxn : 0 ≤ x n) : I n ⊆ E n := by
    intro ω hω c Y j
    constructor
    · intro u v hu huv
      obtain ⟨lo, up⟩ := hω c Y u v hu huv
      exact signedSampleSchurEigenvalue_increment n (ccaAnalysisRows (R n) 0 c ω) Y
        (x n) (y n) lo up j
    · intro e t r he ht hr hz
      exact signedSampleSchurEigenvalue_abs_le_of_zero n (ccaAnalysisRows (R n) 0 c ω)
        Y (x n) (y n) hxn hC (hω c Y) he ht hr j hz
  have previous := gaussian_signedSampleSchur_increment_uniform (q := q) P R hi hl hγ ha hp
    x y hx hy hy₀
  have hsubset : ∀ᶠ n in atTop, I n ⊆ E n := by
    filter_upwards [hx.eventually_const_lt hx₀] with n hn using onEvent n hn.le
  refine ⟨onEvent, ?_, ?_⟩
  · filter_upwards [previous.2.1, hsubset] with n hn hIE
    exact (measureReal_mono (compl_subset_compl.mpr hIE) (measure_ne_top _ _)).trans hn
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' previous.2.2 tendsto_const_nhds
    · filter_upwards [hsubset] with n hIE using measureReal_mono hIE (measure_ne_top _ _)
    · exact .of_forall fun _ ↦ measureReal_le_one

end Papers.arxiv_2612_50207
