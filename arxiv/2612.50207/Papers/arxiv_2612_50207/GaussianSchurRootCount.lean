/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSchurIncrement
public import Papers.arxiv_2612_50207.SignedSchurRootCount
import Mathlib.Tactic

/-! # The Gaussian event for the root-count comparison in Proposition C.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix SphericalDesign MeasureTheory ProbabilityTheory Set Filter
open scoped MatrixOrder Topology

/-- The count comparison holds on the same event as the matrix increment bounds,
simultaneously for both centerings, all second views and all closed windows above a.
The comparison itself uses no Gaussian local law. -/
theorem gaussian_signedSampleSchur_rootCount_uniform {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n))) (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 1) (P n))
    {γ a x₀ y₀ : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 γ))
    (x y : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    let M := (gaussianDesignBound (γ+1) 1)^2
    let C := x₀+1 + (1+(a^2)⁻¹)*M
    let X := fun n (ω : Ω n) (c : Bool) ↦ ccaAnalysisRows (R n) 0 c ω
    let I := fun n ↦ {ω : Ω n | ∀ c (Y : Matrix (Fin n) (Fin (q n)) ℝ) u v, a ≤ u → u ≤ v →
      let H := signedSampleSchur n (X n ω c) Y (x n) (y n)
      (x n*(v-u)) • 1 ≤ H v - H u ∧ H v - H u ≤ (C*(v-u)) • 1}
    let E := fun n ↦ {ω : Ω n | ∀ c (Y : Matrix (Fin n) (Fin (q n)) ℝ) e r,
      0 ≤ r → a ≤ e-r →
      let S := bulkGram n (fromCols (X n ω c) Y)
      let f := signedSampleSchurEigenvalue n (X n ω c) Y (x n) (y n)
      (Finset.univ.filter (fun k ↦ |selectedRidgeRoot (x n) (y n) k S - e| ≤ r)).card ≤
        (Finset.univ.filter (fun j ↦ |f e j| ≤ C*r)).card}
    (∀ n, 0 < n → 0 < x n → 0 < y n → I n ⊆ E n) ∧
      (∀ᶠ n in atTop, (P n).real (E n)ᶜ ≤ Real.exp (-(n:ℝ))) ∧
      Tendsto (fun n ↦ (P n).real (E n)) atTop (𝓝 1) := by
  intro M C X I E
  have hC : 0 ≤ C := by dsimp [C, M]; positivity
  have onEvent (n : ℕ) (hn : 0 < n) (hxn : 0 < x n) (hyn : 0 < y n) : I n ⊆ E n := by
    intro ω hω c Y e r hr he
    exact signedSampleSchur_rootCount_le n (X n ω c) Y hn hxn hyn ha hC (hω c Y) hr he
  have previous := gaussian_signedSampleSchur_increment_uniform (q := q) P R hi hl hγ ha hp
    x y hx hy hy₀
  have hsub : ∀ᶠ n in atTop, I n ⊆ E n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hx.eventually_const_lt hx₀,
      hy.eventually_const_lt hy₀] with n hn hxn hyn using onEvent n hn hxn hyn
  refine ⟨onEvent, ?_, ?_⟩
  · filter_upwards [previous.2.1, hsub] with n hn hIE
    exact (measureReal_mono (compl_subset_compl.mpr hIE) (measure_ne_top _ _)).trans hn
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' previous.2.2 tendsto_const_nhds
    · filter_upwards [hsub] with n hIE using measureReal_mono hIE (measure_ne_top _ _)
    · exact .of_forall fun _ ↦ measureReal_le_one

end Papers.arxiv_2612_50207
