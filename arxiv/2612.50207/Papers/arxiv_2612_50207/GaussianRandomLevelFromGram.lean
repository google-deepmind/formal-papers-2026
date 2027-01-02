/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianLocalEdgeFromGram
public import Papers.arxiv_2612_50207.GaussianCommonWeakLimitAtSize
public import Papers.arxiv_2612_50207.RandomLevelTraceLimit
public import Papers.arxiv_2612_50207.DysonConditionalEdge

/-! # The Gaussian random-level trace limit at the Dyson edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- Lemma C.3 at positive sample sizes. The marginal Gram limits and the two Gaussian
Fan–Johnstone estimates are the random matrix inputs. The same limiting measure
works for every admissible bandwidth and every pair of random evaluation levels,
including levels that converge to the Dyson edge. -/
theorem canonicalBulk_smoothedRidgeTrace_randomLevel_successor
    (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate)
    (p q : ℕ → ℕ) (hp : ∀ n, 0 < p n) {g k x₀ y₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hpRatio : Tendsto (fun n ↦ (p n:ℝ) / ((n+1:ℕ):ℝ)) atTop (𝓝 g))
    (hqRatio : Tendsto (fun n ↦ (q n:ℝ) / ((n+1:ℕ):ℝ)) atTop (𝓝 k))
    (x y : ℕ → ℝ) (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (hxlim : Tendsto x atTop (𝓝 x₀)) (hylim : Tendsto y atTop (𝓝 y₀)) :
    let N := fun n : ℕ ↦ n+1
    let P := fun n ↦ canonicalBulkLaw (N n) (p n) (q n)
    let pair := fun n ↦ canonicalBulkViewPair (N n) (p n) (q n)
    let X := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).2
    let Y := fun c n ω ↦ schurObservationProjection (N n) c * (pair n ω).1
    let S := fun c n ω ↦ bulkGram (N n) (fromCols (X c n ω) (Y c n ω))
    let e := (candidateEdgeValues g k (x₀,y₀)).1
    let dim := fun n ↦ (show 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) by
      have := hp n
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
    ∃ (μ : VectorMeasure ℝ Two) (ν : Measure ℝ), IsFiniteMeasure ν ∧
      (∀ D, MeasurableSet D → (μ D).PosSemidef) ∧
      (∀ D, MeasurableSet D → (μ D).trace = ν.real D) ∧
      (∀ c, HasRidgeMatrixWeakLimitAtSize N P (S c) x y μ) ∧
      (∀ᵐ z ∂ν, z ≤ e) ∧ ν {e} = 0 ∧ ∀ t₀ ≥ e,
        μ.Integrable (fun z ↦ (t₀-z)⁻¹) ∧ ∀ (η : ℕ → ℝ), (∀ᶠ n in atTop, 0 < η n) →
        Tendsto η atTop (𝓝 0) → Tendsto (fun n ↦ (N n:ℝ)^(-(2/3:ℝ))/η n) atTop (𝓝 0) →
        ∀ ε > (0:ℝ), Tendsto (fun n ↦ (N n:ℝ)^(ε-1)/η n) atTop (𝓝 0) →
        ∀ t : Bool → ∀ n, CanonicalBulkSample (N n) (p n) (q n) → ℝ,
        (∀ c, TendsToZeroInProbability P (fun n ω ↦ t c n ω-t₀)) →
        (∀ᶠ n in atTop, ∀ᵐ ω ∂(P n), ∀ c,
          selectedRidgeRoot (x n) (y n) ⟨0,dim n⟩ (S c n ω) ≤ t c n ω) →
        ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c, δ ≤
          ‖smoothedRidgeTrace (N n) (S c n ω) (x n) (y n) (η n) (t c n ω) -
            (-(∫ᵛ z, (t₀-z)⁻¹ ∂•μ))‖}) atTop (𝓝 0) := by
  intro N P pair X Y S e dim
  have hN : Tendsto N atTop atTop := (tendsto_add_atTop_iff_nat 1).mpr tendsto_id
  have hn (n : ℕ) : 0 < N n := Nat.succ_pos n
  obtain ⟨μ,ν,hν,hpos,htr,weak⟩ := canonicalBulk_commonWeakLimit_successor p q hg hk hx₀ hy₀
    hpRatio hqRatio x y hxlim hylim
  let _ : IsFiniteMeasure ν := hν
  have hbound : ∀ᶠ n in atTop, ((p n+q n:ℕ):ℝ)/N n ≤ g+k+1 := by
    filter_upwards [(hpRatio.add hqRatio).eventually_lt_const (show g+k < g+k+1 by linarith)]
      with n hi
    rw [Nat.cast_add,add_div]
    exact hi.le
  have psd (c : Bool) (n : ℕ) (ω : CanonicalBulkSample (N n) (p n) (q n)) :
      (S c n ω).PosSemidef := by
    simpa only [S,bulkGram,conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self (fromCols (X c n ω) (Y c n ω))).smul
        (inv_nonneg.mpr (Nat.cast_nonneg (N n)) : 0 ≤ (N n:ℝ)⁻¹)
  have edgeEq : companionConditionalEdge g k x₀ y₀ = e :=
    companionConditionalEdge_eq_candidateEdge hg hk hx₀ hy₀
  have result (η : ℕ → ℝ) (hpositive : ∀ᶠ n in atTop, 0 < η n) (hη : Tendsto η atTop (𝓝 0))
      (hscale : Tendsto (fun n ↦ (N n:ℝ)^(-(2/3:ℝ))/η n) atTop (𝓝 0))
      (ε : ℝ) (hε : 0 < ε) (hrem : Tendsto (fun n ↦ (N n:ℝ)^(ε-1)/η n) atTop (𝓝 0)) :=
    smoothedRidgeTrace_randomLevel_for_measure N P S x y η hn hN dim (by positivity) hbound
      psd hx hy hη μ ν hpos htr weak (e := e) (by
        rw [← edgeEq]
        exact canonicalBulk_randomLevelEdgeEstimates_of_standardGram hGram hEdge hLaw hn hN hp x y
          hx hy hg hk hx₀ hy₀ hpRatio hqRatio hxlim hylim η hpositive hη hscale hε hrem)
  -- Any one admissible bandwidth gives the same support and boundary integral.
  have bw := powerEdgeBandwidth_along (c := 1) (κ := 1/3) (ε := 1/2) zero_lt_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hN
  have boundary := result _ bw.1 bw.2.1 bw.2.2.1 (1/2) (by norm_num) bw.2.2.2
  refine ⟨μ,ν,hν,hpos,htr,weak,boundary.1,boundary.2.1,?_⟩
  intro t₀ ht₀
  refine ⟨(boundary.2.2 t₀ ht₀).1,?_⟩
  intro η hpositive hη hscale ε hε hrem
  exact ((result η hpositive hη hscale ε hε hrem).2.2 t₀ ht₀).2

end Papers.arxiv_2612_50207.SphericalDesign
