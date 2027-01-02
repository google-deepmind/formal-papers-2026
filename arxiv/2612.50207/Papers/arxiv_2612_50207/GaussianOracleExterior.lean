/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleExteriorAtSignal
public import Papers.arxiv_2612_50207.PosteriorDysonTraceUnits
public import Papers.arxiv_2612_50207.GaussianNoiseEdgeFromGOE
import Mathlib.Tactic

/-! # Gaussian noise roots and traces at the fixed limiting oracle penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- At the fixed oracle penalties, the Gaussian upper-edge theorem supplies a common
noise margin and the overlap trace limits for both centering conventions. The
Fan–Sun–Wang strong-convergence theorem is an explicit probabilistic input. -/
theorem gaussian_fixed_oracle_bulk_limits
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n)) :
    ∃ B : PairedBulkRestoration P (fun c n ↦ ccaAnalysisRows (R n) (μ n) c) ρ,
      ∀ {g k X Y : ℝ}, 0 < g → 0 < k →
      Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g) → Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k) →
      (((ρ^2)^2 < g*k ∧ X = 0 ∧ Y = 0) ∨
        (X ∈ Ioo (0 : ℝ) 1 ∧ Y ∈ Ioo (0 : ℝ) 1 ∧ oracleOverlapEquations g k (ρ^2) X Y)) →
      let x := oracleRidgePenalty g ρ
      let y := oracleRidgePenalty k ρ
      let a := ρ/(1-ρ^2)
      ∃ η > (0 : ℝ), ∀ c,
        Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y ρ η (B.noise c n ω)}) atTop (𝓝 0) ∧
        TendsToZeroInProbability P (fun n ω ↦
          dist (bulkResolventTraces n (B.noise c n ω) x y ρ) (a*(1-X),a*(1-Y))) ∧
        ∀ i j, TendsToZeroInProbability P (fun n ω ↦
          a * (effectiveBlock n x y ρ i j (B.noise c n ω)).trace / n -
            oraclePosteriorTraceMatrix ρ X Y i j) := by
  have hρa : |ρ| < 1 := by rwa [abs_of_pos hρ]
  have hr := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 hρa)
  obtain ⟨B,hB⟩ := gaussian_paired_noise_upper_edge_of_fanSunWang hFSW P R μ u v hu hv hρa hi hl
  refine ⟨B, ?_⟩
  intro g k X Y hg hk hp hq hcase x y a
  have hx : 0 < x := div_pos (mul_pos hg hr) (sq_pos_of_pos hρ)
  have hy : 0 < y := div_pos (mul_pos hk hr) (sq_pos_of_pos hρ)
  have ha : 0 < a := div_pos hρ hr
  let e := (candidateEdgeValues g k (x,y)).1
  have id : e < ρ ∧ exteriorTracePair g k x y ρ = (a*(1-X),a*(1-Y)) ∧ 1-ρ^2*X*Y ≠ 0 := by
    rcases hcase with ⟨h,rfl,rfl⟩ | ⟨hX,hY,h⟩
    · obtain ⟨hlt,he⟩ := oracle_subcritical_exterior hg hk hρ hρ₁ h
      exact ⟨hlt, by simpa using he, by simp⟩
    · obtain ⟨hlt,he⟩ := oracle_informative_exterior hg hk hρ hρ₁ hX hY h
      have h₁ := mul_lt_mul_of_pos_left hY.2 (mul_pos (sq_pos_of_pos hρ) hX.1)
      have h₂ := mul_lt_mul_of_pos_left hX.2 (sq_pos_of_pos hρ)
      simp only [mul_one] at h₁ h₂
      exact ⟨hlt,he,(sub_pos.mpr (h₁.trans (h₂.trans (sub_pos.mp hr)))).ne'⟩
  let η := (ρ-e)/2
  have hη : 0 < η := half_pos (sub_pos.mpr id.1)
  have H := hB hg hk hx hy hp hq η hη
  let δ := 1-(e+η)
  have hδ : 0 < δ := by dsimp [δ,η]; linarith only [id.1,hρ₁]
  have ht : 1-δ < ρ := by dsimp [δ,η]; linarith only [id.1]
  refine ⟨η,hη,?_⟩
  intro c
  have outside (s d : ℝ) (hs : e+η+d ≤ s) :
      Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y s d (B.noise c n ω)}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    intro ω hbad
    by_contra hn
    apply hbad
    intro j
    have hj : selectedRidgeRoot x y j (bulkGram n (B.noise c n ω)) ≤ e+η :=
      le_of_not_gt fun h ↦ hn ⟨c,j,h⟩
    exact (add_le_add hj le_rfl).trans hs
  have hgap := outside 1 δ (by dsimp [δ]; linarith)
  have htr := B.trace_convergence_of_noise_margin hg hk hx hy hp hq c hδ hgap ht id.1
  rw [id.2.1] at htr
  refine ⟨outside ρ η (by dsimp [η]; linarith), htr, ?_⟩
  intro i j
  let z := exteriorTracePair g k x y ρ
  let F := dysonTraceMatrix ρ z.1 z.2
  have hF : a • F = oraclePosteriorTraceMatrix ρ X Y := by
    dsimp only [F,z]
    rw [id.2.1]
    exact oracle_scaled_dysonTraceMatrix ρ X Y hρ.ne' hr.ne' id.2.2
  have heff := B.effective_trace_of_noise_margin hg hk hx hy hp hq c hδ hgap ht id.1 i j
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (heff (ε/a) (div_pos hε ha)) (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω hω
  let s := (effectiveBlock n x y ρ i j (B.noise c n ω)).trace
  change ε ≤ |a*s/n - oraclePosteriorTraceMatrix ρ X Y i j| at hω
  change ε/a ≤ |s/n - F i j|
  rw [← hF] at hω
  change ε ≤ |a*s/n-a*F i j| at hω
  rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos ha] at hω
  exact (div_le_iff₀' ha).2 hω

end Papers.arxiv_2612_50207.SphericalDesign
