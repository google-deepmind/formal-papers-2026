/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianFiniteOracleLimits
public import Papers.arxiv_2612_50207.GaussianPosteriorCoupling
import Mathlib.Tactic

/-! # The two lowest posterior eigenvalues above the detection threshold -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

private theorem second_lower_tail {P : ∀ n, Measure (Ω n)}
    {u v : ∀ n, Ω n → ℝ} {m : ℝ} (hu : TendsToZeroInProbability P u)
    (hgap : ∀ s < m, Tendsto (fun n ↦ P n {ω | v n ω - u n ω < s}) atTop (𝓝 0))
    {s : ℝ} (hs : s < m) : Tendsto (fun n ↦ P n {ω | v n ω < s}) atTop (𝓝 0) := by
  let d := (m-s)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hs)
  have h := (hu d hd).add (hgap (s+d) (by dsimp [d]; linarith))
  rw [zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
  intro n
  refine (measure_mono (t := {ω | d ≤ |u n ω|} ∪ {ω | v n ω - u n ω < s+d}) ?_).trans
    (measure_union_le _ _)
  intro ω hω
  by_cases hu' : d ≤ |u n ω|
  · exact Or.inl hu'
  · right
    change v n ω < s at hω
    change v n ω - u n ω < s+d
    linarith only [(abs_lt.mp (lt_of_not_ge hu')).1, hω]

/-- In the supercritical Gaussian model the least eigenvalue of the original posterior
matrix converges to zero. A common positive constant bounds both the second eigenvalue
and its gap above the first from below with high probability, under either centering
convention. The Gaussian bulk edge theorem of Fan–Sun–Wang is an explicit hypothesis. -/
theorem gaussian_supercritical_posterior_eigenvalues
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n)) :
    ∃ B : PairedBulkRestoration P (fun c n ↦ ccaAnalysisRows (R n) (μ n) c) ρ,
      ∀ {g k : ℝ}, 0 < g → 0 < k →
      Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g) → Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k) →
      g*k < (ρ^2)^2 →
      let data c n (ω : Ω n) i := WithLp.toLp 2 (ccaAnalysisRows (R n) (μ n) c ω i)
      let A c n (ω : Ω n) := sphericalPosteriorSignalBlocks n (p n) (q n) ρ (data c n ω) (B.rotation n)
      let κ c n (ω : Ω n) := sphericalPosteriorLowEigenvalues n (p n) (q n) ρ (data c n ω)
      ∃ C > (0 : ℝ), ∃ m > (0 : ℝ), ∀ c,
        Tendsto (fun n ↦ P n {ω | C < ‖(A c n ω).toBlocks₁₂‖}) atTop (𝓝 0) ∧
        TendsToZeroInProbability P (fun n ω ↦ (κ c n ω).1) ∧
        ∀ s < m, Tendsto (fun n ↦ P n {ω | (κ c n ω).2 < s}) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ P n {ω | (κ c n ω).2 - (κ c n ω).1 < s}) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := gaussian_finite_oracle_bulk_limits hFSW P R μ u v hu hv hρ hρ₁ hi hl
  refine ⟨B, ?_⟩
  intro g k hg hk hp hq hthr data A κ
  have hr : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ])
  obtain ⟨X,hX,Y,hY,he⟩ :=
    (interior_overlaps_iff_above_threshold hg hk (sq_pos_of_pos hρ) hr).2 hthr
  obtain ⟨b,hb,δ,_,hbulk⟩ := hB hg hk hp hq (Or.inr ⟨hX,hY,he⟩)
  obtain ⟨C,hC,hcoupling⟩ :=
    gaussian_posterior_coupling_bound P R μ u v hu hv hρ hρ₁ hi hl B hg hk hp hq
  let m := min b (oraclePlantedSchur g k (ρ^2) X Y).trace / (1+C/b)^2
  have hm : 0 < m := div_pos
    (lt_min hb (oraclePlantedSchur_of_interior_overlaps hg hk (sq_pos_of_pos hρ) hr hX hY he).1)
    (sq_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hC.le hb.le)))
  refine ⟨C,hC,m,hm,?_⟩
  intro c
  have hb' := (hbulk c).2.2.1
  have hjoint : Tendsto (fun n ↦ P n
      {ω | b • 1 ≤ (A c n ω).toBlocks₂₂ ∧ ‖(A c n ω).toBlocks₁₂‖ ≤ C}ᶜ) atTop (𝓝 0) := by
    have h := hb'.add (hcoupling c)
    rw [zero_add] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    intro n
    refine (measure_mono (t := {ω | b • 1 ≤ (A c n ω).toBlocks₂₂}ᶜ ∪
      {ω | C < ‖(A c n ω).toBlocks₁₂‖}) ?_).trans (measure_union_le _ _)
    intro ω hbad
    by_cases hfloor : b • 1 ≤ (A c n ω).toBlocks₂₂
    · exact Or.inr (lt_of_not_ge (fun h ↦ hbad ⟨hfloor,h⟩))
    · exact Or.inl hfloor
  obtain ⟨_,hfirst,hgap⟩ := B.posterior_gap_of_bulk_traces hρ hρ₁ hg hk hp hq hX hY he c
    (hbulk c).1.trace hb hC.le hjoint
  exact ⟨hcoupling c,hfirst,fun s hs ↦ ⟨second_lower_tail hfirst hgap hs,hgap s hs⟩⟩

end Papers.arxiv_2612_50207.SphericalDesign
