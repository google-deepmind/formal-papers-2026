/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EmpiricalCutoffTail
public import Papers.arxiv_2612_50207.LimitingCutoffTail
public import Papers.arxiv_2612_50207.MatrixTraceVariation
public import Papers.arxiv_2612_50207.RandomCenterBounds
public import Papers.arxiv_2612_50207.GaussianEdgeTruncation
public import Papers.arxiv_2612_50207.GaussianLimitingEdgeMass
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Tactic

/-! # The smoothed bulk trace at a random center (Lemma C.3) -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix MeasureTheory ProbabilityTheory Set SphericalDesign
open scoped Topology BoundedContinuousFunction Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- Lemma C.3. For either centering let the evaluation level lie at or above its
leading bulk root and tend in probability to a deterministic t₀ ≥ e. The full
smoothed trace converges jointly for the two fits to the negative matrix integral
of the inverse kernel. At t₀ = e the integral is absolutely convergent with respect
to the variation of the limiting matrix measure. The trace measure is specified
by its values on measurable sets. -/
theorem gaussian_smoothedRidgeTrace_randomCenter
    {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n)))
    (T : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (q n)))
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 1) (P n))
    (hp : ∀ n, 0 < p n) {γ x₀ y₀ a : ℝ} (hγ : 0 < γ)
    (hγn : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 γ))
    {γy : ℝ} (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 γy))
    (x y : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (ha : 0 < a)
    (eₙ : Bool → ∀ n, Ω n → ℝ) (e : ℝ)
    (he : ∀ c, TendsToZeroInProbability P (fun n ω ↦ eₙ c n ω-e))
    (ν : Bool → Measure ℝ) [∀ c, IsFiniteMeasure (ν c)]
    (μ : Bool → VectorMeasure ℝ Two)
    (hpos : ∀ c s, MeasurableSet s → ((μ c) s).PosSemidef)
    (htrace : ∀ c s, MeasurableSet s → ((μ c) s).trace = (ν c).real s)
    (hsupp : ∀ c, ∀ᵐ z ∂(ν c), z ≤ e)
    (L : Bool → ∀ n, Ω n → ℝ → ℝ) (m₀ : Bool → ∀ n, Ω n → ℝ → ℂ)
    (G : Bool → ∀ n, Set (Ω n)) (hG : ∀ c, Tendsto (fun n ↦ (P n).real (G c n)ᶜ) atTop (𝓝 0))
    {R₀ A : ℝ} (hR₀ : 0 < R₀) (hA : 0 ≤ A) :
    let d := fun n : ℕ ↦ (n:ℝ)^(-(2/3:ℝ))
    let C := x₀+1 + (1+(a^2)⁻¹)*(gaussianDesignBound (γ+1) 1)^2
    let X := fun c n (ω : Ω n) ↦ ccaAnalysisRows (R n) 0 c ω
    let Y := fun c n (ω : Ω n) ↦ ccaAnalysisRows (T n) 0 c ω
    let S := fun c n (ω : Ω n) ↦ bulkGram n (fromCols (X c n ω) (Y c n ω))
    let err := fun c n ω t ↦
      signedSampleSchurMinEigenvalue n (X c n ω) (Y c n ω) (x n) (y n) (hp n) t - L c n ω t
    (∀ c, ∀ᶠ n in atTop, ∀ ω ∈ G c n, a+R₀ ≤ eₙ c n ω ∧
      L c n ω (eₙ c n ω-d n) ≤ 0 ∧ 0 ≤ L c n ω (eₙ c n ω+d n)) →
    (∀ c, IsBoundedInProbabilityAtRate P
      (fun n ↦ (G c n).indicator (fun ω ↦ err c n ω (eₙ c n ω-d n))) d) →
    (∀ c, IsBoundedInProbabilityAtRate P
      (fun n ↦ (G c n).indicator (fun ω ↦ err c n ω (eₙ c n ω+d n))) d) →
    (∀ c, ∀ᶠ n : ℕ in atTop, ∀ ω ∈ G c n, ∀ w : ℝ, d n ≤ w → w ≤ C*R₀ →
      (m₀ c n ω w).im ≤ A*Real.sqrt w) →
    (∀ c, HasAveragedLocalLawOn P (G c)
      (fun n ω w ↦ signedSampleSchurNormalizedTrace n (X c n ω) (Y c n ω) (x n) (y n) (eₙ c n ω) w)
      (m₀ c) (1/3) (C*R₀)) →
    (∀ c, HasRidgeMatrixWeakLimit P (S c) x y (μ c)) →
    let dim := fun n : ℕ ↦ (show 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) by
      have := hp n
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
    let s := fun c n (ω : Ω n) ↦ selectedRidgeRoot (x n) (y n) ⟨0,dim n⟩ (S c n ω)
    ∀ {η : ℕ → ℝ} {ε : ℝ}, EdgeTruncationBandwidth η ε →
    ∀ {t₀ : ℝ}, e ≤ t₀ → ∀ t : Bool → ∀ n, Ω n → ℝ,
    (∀ c, TendsToZeroInProbability P (fun n ω ↦ t c n ω-t₀)) →
    (∀ᶠ n in atTop, ∀ᵐ ω ∂(P n), ∀ c, s c n ω ≤ t c n ω) →
    let Gη := fun c n (ω : Ω n) ↦ smoothedRidgeTrace n (S c n ω) (x n) (y n) (η n) (t c n ω)
    let target := fun c ↦ -(∫ᵛ z, (t₀-z)⁻¹ ∂•(μ c))
    (∀ c, (μ c).Integrable (fun z ↦ (t₀-z)⁻¹)) ∧
      ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c, δ ≤ ‖Gη c n ω-target c‖}) atTop (𝓝 0) := by
  intro d C X Y S err hshape hminus hplus hsqrt hlaw hweak dim s η ε hη t₀ he₀ t ht habove Gη target
  let K := 2*(γ+1)*A*C*Real.sqrt C
  have hdom (c : Bool) := matrixTrace_variation_le (μ c) (ν c) (hpos c) (htrace c)
  let (c : Bool) : IsFiniteMeasure (μ c).variation := isFiniteMeasure_of_le (ν c) (hdom c)
  have hscalar (c : Bool) := (hweak c).trace (ν := ν c) (fun f ↦
    matrixTrace_integral_eq (μ c) (ν c) (hpos c) (htrace c) (f.integrable (ν c)))
  have hedge := gaussian_limitingTrace_edgeMass_and_boundaryIntegral P R T hi hl hp hγ hγn x y
    hx hy hx₀ hy₀ ha eₙ e he ν L m₀ G hG hR₀ hA hshape hminus hplus hsqrt hlaw hscalar
  have limitTail (c : Bool) {τ : ℝ} (hτ : 0 < τ) (hr : 2*τ ≤ R₀/8) :=
    limitingInverse_integrable_and_cutoff_tail (μ c) (ν c) (hdom c) (hsupp c) (hedge c).1
      (hedge c).2.1 (fun r hp hr ↦ ((hedge c).2.2 r hp hr).2) he₀ hτ hr
  refine ⟨fun c ↦ (limitTail c (τ := R₀/32) (by positivity) (by linarith)).1, ?_⟩
  intro δ hδ
  have hδ₄ : 0 < δ/4 := by positivity
  -- Fix one cutoff for this tolerance before taking n to infinity.
  have small (a b : ℝ) : ∀ᶠ τ : ℝ in 𝓝[>] 0, a*Real.sqrt (b*τ) < δ/4 := by
    have hc : Continuous (fun τ : ℝ ↦ a*Real.sqrt (b*τ)) := by fun_prop
    have hz : Tendsto (fun τ : ℝ ↦ a*Real.sqrt (b*τ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hz.eventually_lt_const hδ₄
  have hwidth : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ < R₀/24 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const (by positivity)
  have hposτ : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
  obtain ⟨τ,hτ₀,hw,hemp,hlim⟩ := (hposτ.and
    (hwidth.and ((small (64*K) 3).and (small (512*K) 2)))).exists
  have hτ : 0 < τ := hτ₀
  have h3 : 0 < 3*τ := by positivity
  have h3R : 3*τ < R₀/8 := by linarith
  have hpen := (hx.eventually_const_lt hx₀).and (hy.eventually_const_lt hy₀)
  let χ := fixedEdgeCutoff e τ
  let cut := fun c n (ω : Ω n) ↦ cutoffSmoothedRidgeTrace n (S c n ω) (x n) (y n) χ (η n) (t c n ω)
  let targetχ := fun c ↦ -(∫ᵛ z, χ z * (t₀-z)⁻¹ ∂•(μ c))
  have htarget (c : Bool) : ‖targetχ c - target c‖ < δ/4 := by
    apply lt_of_le_of_lt _ hlim
    simpa only [targetχ, target, neg_sub_neg] using (limitTail c hτ (by linarith)).2
  let badCut := fun n ↦ {ω : Ω n | ∃ c, δ/4 ≤ ‖cut c n ω-targetχ c‖}
  have hcut : Tendsto (fun n ↦ P n (badCut n)) atTop (𝓝 0) :=
    (paired_cutoffSmoothedRidgeTrace_tendsTo P R T hγn hq x y hpen μ he₀ hτ hη.tendsto_zero
      t ht hweak).2 (δ/4) hδ₄
  let rem := fun n : ℕ ↦ 3*((n:ℝ)^(ε-1)/η n)
  let bnd := fun n ↦ 64*K*Real.sqrt (3*τ) + rem n
  let good := fun n ↦ {ω : Ω n | ∀ c, HasUniformEdgeTruncation n (S c n ω) (x n) (y n)
    (dim n) (3*τ) (η n) (bnd n)}
  have hgood : Tendsto (fun n ↦ P n (good n)ᶜ) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) (good n)ᶜ)).mp
      (gaussian_edgeTruncation_highProbability P R T hi hl hp hγ hγn x y hx hy hx₀ hy₀ ha
        eₙ L m₀ G hG hR₀ hA hshape hminus hplus hsqrt hlaw hη h3 h3R).1
  have hrem : Tendsto rem atTop (𝓝 0) := by simpa only [mul_zero] using hη.remainder.const_mul 3
  have hd : Tendsto d atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (2/3:ℝ))).comp tendsto_natCast_atTop_atTop
  have hfloor := ((hx.eventually_const_lt (half_lt_self hx₀)).mono fun _ h ↦ h.le).and
    (hy.eventually_const_lt hy₀)
  let far := fun c n ↦ {ω : Ω n | e+τ < s c n ω}
  have hfar (c : Bool) : Tendsto (fun n ↦ P n (far c n)) atTop (𝓝 0) := by
    apply leadingRoot_upperTail_of_confinement (eₙ := eₙ c) (d := d) _ hd (he c) hτ
    exact signedSampleSchur_leadingRoot_confinement_fixed_offsets P (X c) (Y c) hp x y
      (half_pos hx₀) hfloor (eₙ c) (L c) (G c) (hG c) (add_pos ha hR₀) (hshape c) (hminus c) (hplus c)
  have hsum := ((hgood.add hcut).add (hfar false)).add (hfar true)
  simp only [add_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hpen, habove, hrem.eventually_lt_const hδ₄] with n hpens above hr
  have hsub : {ω : Ω n | ∃ c, δ ≤ ‖Gη c n ω-target c‖} ≤ᵐ[P n]
      (((good n)ᶜ ∪ badCut n) ∪ far false n) ∪ far true n := by
    filter_upwards [above] with ω hlevel
    rintro ⟨c,hbad⟩
    by_contra hout
    have hg : ω ∈ good n := by
      by_contra hg'
      exact hout (Or.inl (Or.inl (Or.inl hg')))
    have hclose : s c n ω ≤ e+τ := by
      by_contra! hfar'
      cases c
      · exact hout (Or.inl (Or.inr hfar'))
      · exact hout (Or.inr hfar')
    have hmiddle : ‖cut c n ω-targetχ c‖ < δ/4 := by
      by_contra! h
      exact hout (Or.inl (Or.inl (Or.inr ⟨c,h⟩)))
    have hS : (S c n ω).PosSemidef := by
      simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_conjTranspose_mul_self (fromCols (X c n ω) (Y c n ω))).smul
          (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n:ℝ)⁻¹)
    have htail : ‖Gη c n ω - cut c n ω‖ ≤ bnd n :=
      smoothedRidgeTrace_sub_cutoff_le n (S c n ω) (x n) (y n) (dim n) hS hpens.1 hpens.2
        hτ hclose (hlevel c) (hg c)
    have h₁ := dist_triangle (Gη c n ω) (cut c n ω) (target c)
    have h₂ := dist_triangle (cut c n ω) (targetχ c) (target c)
    simp only [dist_eq_norm] at h₁ h₂
    dsimp only [bnd] at htail
    linarith only [hbad,htail,hemp,hr,hmiddle,htarget c,h₁,h₂]
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))

end Papers.arxiv_2612_50207
