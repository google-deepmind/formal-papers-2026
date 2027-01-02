/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianRandomLevelFromGram
public import Papers.arxiv_2612_50207.RandomLevelTransport

/-! # The Gaussian bulk trace at a level depending on the full data -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- On any realization of the canonical Gaussian sample, the common measure has no mass
above or at the edge. Its inverse kernel is integrable at every level down to the edge,
and its integral gives the limit at a level chosen using the full observations. -/
theorem canonicalBulk_randomLevel_with_boundary_on_extension
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate) (p q : ℕ → ℕ)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Z : ∀ n, Ω n → CanonicalBulkSample n (p n) (q n))
    (hZ : ∀ n, HasLaw (Z n) (canonicalBulkLaw n (p n) (q n)) (P n))
    {g k x₀ y₀ : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (x y : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (μ : VectorMeasure ℝ Two) (ν : Measure ℝ)
    [IsFiniteMeasure ν] (hpos : ∀ D, MeasurableSet D → (μ D).PosSemidef)
    (htr : ∀ D, MeasurableSet D → (μ D).trace = ν.real D)
    (hw : ∀ c, HasRidgeMatrixWeakLimitAtSize id (fun n ↦ canonicalBulkLaw n (p n) (q n))
      (fun n ↦ canonicalBulkGram n (p n) (q n) c) x y μ)
    {η : ℕ → ℝ} {ε : ℝ} (hη : EdgeTruncationBandwidth η ε) :
    let e := (candidateEdgeValues g k (x₀,y₀)).1
    (∀ᵐ z ∂ν, z ≤ e) ∧ ν {e} = 0 ∧ ∀ t₀ ≥ e,
      μ.Integrable (fun z ↦ (t₀-z)⁻¹) ∧ ∀ (t : Bool → ∀ n, Ω n → ℝ),
        (∀ c, TendsToZeroInProbability P (fun n ω ↦ t c n ω-t₀)) →
        (∀ᶠ n in atTop, ∀ᵐ ω ∂(P n), ∀ c j, selectedRidgeRoot (x n) (y n) j
          (canonicalBulkGram n (p n) (q n) c (Z n ω)) ≤ t c n ω) →
        ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c, δ ≤
          ‖smoothedRidgeTrace n (canonicalBulkGram n (p n) (q n) c (Z n ω))
            (x n) (y n) (η n) (t c n ω) - (-(∫ᵛ z, (t₀-z)⁻¹ ∂•μ))‖}) atTop (𝓝 0) := by
  intro e
  have tail : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < p n ∧ 0 < x n ∧ 0 < y n := by
    filter_upwards [eventually_ge_atTop 1, hp.eventually_const_lt hg,
      hx.eventually_const_lt hx₀, hy.eventually_const_lt hy₀] with n hn hpn hxn hyn
    refine ⟨by omega, ?_, hxn, hyn⟩
    by_contra! h
    have hpz : p n = 0 := by omega
    simp [hpz] at hpn
  obtain ⟨M, hM⟩ := eventually_atTop.1 tail
  -- The local estimates require positive dimensions and penalties at each index.
  -- Discarding this finite prefix does not change convergence in probability.
  let N := fun n : ℕ ↦ n+M
  have hN : Tendsto N atTop atTop := (tendsto_add_atTop_iff_nat M).mpr tendsto_id
  have pos n := hM (N n) (show M ≤ N n by dsimp [N]; omega)
  let S := fun c n ↦ canonicalBulkGram (N n) (p (N n)) (q (N n)) c
  let Q := fun n ↦ canonicalBulkLaw (N n) (p (N n)) (q (N n))
  have dim (n : ℕ) : 0 < Fintype.card (Fin (p (N n)) ⊕ Fin (q (N n))) := by
    have := (pos n).2.1
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have weak (c : Bool) : HasRidgeMatrixWeakLimitAtSize N Q (S c) (x ∘ N) (y ∘ N) μ :=
    fun f δ hδ ↦ (hw c f δ hδ).comp hN
  have localEdge : RandomLevelEdgeEstimates N Q S (x ∘ N) (y ∘ N) (η ∘ N) dim e := by
    let pair n := canonicalBulkViewPair (N n) (p (N n)) (q (N n))
    have hS : S = fun c n ω ↦ bulkGram (N n) (fromCols
        (schurObservationProjection (N n) c * (pair n ω).2)
        (schurObservationProjection (N n) c * (pair n ω).1)) := by
      funext c n ω
      exact canonicalBulkGram_eq_projectedViews _ _ _ c ω
    rw [hS]
    simpa only [Q, e, pair, companionConditionalEdge_eq_candidateEdge hg hk hx₀ hy₀] using
      canonicalBulk_randomLevelEdgeEstimates_of_standardGram hGram hEdge hLaw
        (N := N) (p := fun n ↦ p (N n)) (q := fun n ↦ q (N n)) (fun n ↦ (pos n).1) hN
        (fun n ↦ (pos n).2.1) (x ∘ N) (y ∘ N) (fun n ↦ (pos n).2.2.1)
        (fun n ↦ (pos n).2.2.2) hg hk hx₀ hy₀ (hp.comp hN) (hq.comp hN)
        (hx.comp hN) (hy.comp hN) (η ∘ N) (hN.eventually hη.eventually_pos)
        (hη.tendsto_zero.comp hN) (hη.confinement.comp hN) hη.exponent_pos (hη.remainder.comp hN)
  have hdim : ∀ᶠ n in atTop, ((p (N n)+q (N n):ℕ):ℝ)/N n ≤ g+k+1 := by
    filter_upwards [hN.eventually ((hp.add hq).eventually_lt_const (show g+k < g+k+1 by linarith))]
      with n hn
    rw [Nat.cast_add, add_div]
    exact hn.le
  have hlaw (n : ℕ) : HasLaw (Z (N n)) (Q n) (P (N n)) := hZ (N n)
  let (n : ℕ) : IsProbabilityMeasure (Q n) := by dsimp only [Q, canonicalBulkLaw]; infer_instance
  -- Transfer the bulk estimates first, then evaluate at the full-data random level.
  have result := smoothedRidgeTrace_randomLevel_for_measure N (fun n ↦ P (N n))
    (fun c n ω ↦ S c n (Z (N n) ω)) (x ∘ N) (y ∘ N) (η ∘ N) (fun n ↦ (pos n).1) hN
    dim (by positivity) hdim (fun c n ω ↦ empiricalGram_posSemidef _)
    (fun n ↦ (pos n).2.2.1) (fun n ↦ (pos n).2.2.2) (hη.tendsto_zero.comp hN)
    μ ν hpos htr (fun c ↦ (weak c).comp_hasLaw hlaw) (localEdge.comp_hasLaw hlaw)
  refine ⟨result.1, result.2.1, ?_⟩
  intro t₀ he
  obtain ⟨hint, hlevel⟩ := result.2.2 t₀ he
  refine ⟨hint, ?_⟩
  intro t ht habove
  have hhigh : ∀ᶠ n in atTop, ∀ᵐ ω ∂(P (N n)), ∀ c,
      selectedRidgeRoot (x (N n)) (y (N n)) ⟨0,dim n⟩ (S c n (Z (N n) ω)) ≤ t c (N n) ω := by
    filter_upwards [hN.eventually habove] with n h
    exact h.mono fun ω hω c ↦ hω c _
  have conv := hlevel (fun c n ↦ t c (N n)) (fun c δ hδ ↦ (ht c δ hδ).comp hN) hhigh
  exact fun δ hδ ↦ (tendsto_add_atTop_iff_nat M).mp (conv δ hδ)

/-- The bulk trace converges at a level chosen from a larger experiment containing the
Gaussian noise sample. The level can depend on all observations. The assumptions on the
bulk law and its weak limit concern only the canonical Gaussian experiment. -/
theorem canonicalBulk_randomLevel_on_extension
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate) (p q : ℕ → ℕ)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Z : ∀ n, Ω n → CanonicalBulkSample n (p n) (q n))
    (hZ : ∀ n, HasLaw (Z n) (canonicalBulkLaw n (p n) (q n)) (P n))
    {g k x₀ y₀ : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (x y : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (μ : VectorMeasure ℝ Two) (ν : Measure ℝ)
    [IsFiniteMeasure ν] (hpos : ∀ D, MeasurableSet D → (μ D).PosSemidef)
    (htr : ∀ D, MeasurableSet D → (μ D).trace = ν.real D)
    (hw : ∀ c, HasRidgeMatrixWeakLimitAtSize id (fun n ↦ canonicalBulkLaw n (p n) (q n))
      (fun n ↦ canonicalBulkGram n (p n) (q n) c) x y μ)
    {η : ℕ → ℝ} {ε : ℝ} (hη : EdgeTruncationBandwidth η ε) {t₀ : ℝ}
    (he : (candidateEdgeValues g k (x₀,y₀)).1 ≤ t₀)
    (t : Bool → ∀ n, Ω n → ℝ)
    (ht : ∀ c, TendsToZeroInProbability P (fun n ω ↦ t c n ω-t₀))
    (habove : ∀ᶠ n in atTop, ∀ᵐ ω ∂(P n), ∀ c j, selectedRidgeRoot (x n) (y n) j
      (canonicalBulkGram n (p n) (q n) c (Z n ω)) ≤ t c n ω) :
    μ.Integrable (fun z ↦ (t₀-z)⁻¹) ∧ ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c, δ ≤
      ‖smoothedRidgeTrace n (canonicalBulkGram n (p n) (q n) c (Z n ω))
        (x n) (y n) (η n) (t c n ω) - (-(∫ᵛ z, (t₀-z)⁻¹ ∂•μ))‖}) atTop (𝓝 0) := by
  have h := canonicalBulk_randomLevel_with_boundary_on_extension hGram hEdge hLaw p q P Z hZ
    hg hk hp hq x y hx hy hx₀ hy₀ μ ν hpos htr hw hη
  have hl := h.2.2 t₀ he
  exact ⟨hl.1, hl.2 t ht habove⟩

end Papers.arxiv_2612_50207.SphericalDesign
