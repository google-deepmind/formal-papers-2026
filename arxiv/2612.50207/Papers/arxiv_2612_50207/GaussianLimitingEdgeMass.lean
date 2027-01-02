/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianLocalPencilCount
public import Papers.arxiv_2612_50207.LimitingRidgeEdgeMass
public import Papers.arxiv_2612_50207.LimitingBoundaryIntegral
import Mathlib.Tactic

/-! # The limiting weighted spectral measure at the Gaussian edge (Lemma C.3) -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix MeasureTheory ProbabilityTheory Set SphericalDesign
open scoped Topology BoundedContinuousFunction

/-- The deterministic trace measure in the global weak law has mass of order r^(3/2)
at the upper edge. Its boundary kernel is integrable and its final interval contributes
at most a constant times √r. The edge estimates and the global weak law are stated for
each centering convention. No rate for convergence of the conditional center is needed. -/
theorem gaussian_limitingTrace_edgeMass_and_boundaryIntegral
    {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n)))
    (T : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (q n)))
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 1) (P n))
    (hp : ∀ n, 0 < p n) {γ x₀ y₀ a : ℝ} (hγ : 0 < γ)
    (hγn : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 γ))
    (x y : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (ha : 0 < a)
    (eₙ : Bool → ∀ n, Ω n → ℝ) (e : ℝ)
    (he : ∀ c, TendsToZeroInProbability P (fun n ω ↦ eₙ c n ω-e))
    (ν : Bool → Measure ℝ) [∀ c, IsFiniteMeasure (ν c)]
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
    (∀ c (f : ℝ →ᵇ ℝ), TendsToZeroInProbability P
      (fun n ω ↦ ridgeEdgeTraceTest n (S c n ω) (x n) (y n) f - ∫ z, f z ∂(ν c))) →
    let K := 2*(γ+1)*A*C*Real.sqrt C
    ∀ c : Bool, (ν c) {e} = 0 ∧ IntegrableOn (fun z : ℝ ↦ (e-z)⁻¹) (Iic e) (ν c) ∧
      ∀ r : ℝ, 0 < r → r ≤ R₀/8 →
        (ν c).real (Icc (e-r) e) ≤ (64*K)*(r*Real.sqrt r) ∧
        (∫ z in Icc (e-r) e, (e-z)⁻¹ ∂(ν c)) ≤ (512*K)*Real.sqrt r := by
  intro d C X Y S err hshape hminus hplus hsqrt hlaw hweak K c
  let dim := fun n : ℕ ↦ (show 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)) by
    have := hp n
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega)
  have hK : 0 ≤ K := by dsimp only [K, C]; positivity
  have mass (r : ℝ) (hr : 0 < r) (hR : r ≤ R₀/8) :
      (ν c).real (Icc (e-r) e) ≤ (64*K)*(r*Real.sqrt r) := by
    let η : ℕ → ℝ := fun _ ↦ r/2
    have pos (n : ℕ) : 0 < η n := half_pos hr
    have cap (n : ℕ) : η n ≤ R₀ := by dsimp [η]; linarith
    have hd : Tendsto d atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : 0 < (2/3:ℝ))).comp tendsto_natCast_atTop_atTop
    have hband : Tendsto (fun n ↦ d n / η n) atTop (𝓝 0) := by
      simpa only [η, zero_div] using hd.div_const (r/2)
    let roots := fun n (ω : Ω n) i ↦ selectedRidgeRoot (x n) (y n) i (S c n ω)
    let grid := fun n ↦ EdgeRadiusGrid.dyadic (pos n) (cap n)
    let counted := fun n ↦ {ω : Ω n | |roots n ω ⟨0,dim n⟩ - eₙ c n ω| ≤ η n ∧
      ∀ j : Fin ((grid n).steps+1), let u := (grid n).radius j
        ((Finset.univ.filter fun i ↦ |roots n ω i-eₙ c n ω| ≤ u).card : ℝ) ≤
          K*n*(u*Real.sqrt u)+(n:ℝ)^(1/2:ℝ)}
    have hcount : Tendsto (fun n ↦ (P n).real (counted n)ᶜ) atTop (𝓝 0) :=
      (gaussian_localPencilCount_highProbability P R hi hl c (Y c) hp hγ hγn x y hx hy hx₀ hy₀
        ha (eₙ c) (L c) (m₀ c) (G c) (hG c) pos cap hA (by norm_num : 0 < (1/2:ℝ)) hband
        (hshape c) (hminus c) (hplus c) (hsqrt c) (hlaw c)).1
    let far := fun n ↦ {ω : Ω n | r/2 ≤ |eₙ c n ω-e|}
    have hfar : Tendsto (fun n ↦ (P n).real (far n)) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) (far n))).mpr
        (he c (r/2) (half_pos hr))
    let ok := fun n ↦ counted n ∩ (far n)ᶜ
    have hok : Tendsto (fun n ↦ (P n).real (ok n)ᶜ) atTop (𝓝 0) := by
      have hsum := hcount.add hfar
      rw [add_zero] at hsum
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ ↦ measureReal_nonneg) ?_
      intro n
      simpa only [ok, compl_inter, compl_compl] using measureReal_union_le (μ := P n) (counted n)ᶜ (far n)
    apply limitingRidgeTrace_edgeMass_of_localCount (R₀ := R₀) P (S c) x y dim (ν c) hr
      (half_pos hr) (half_le_self hr.le) (by linarith only [hR]) hK
      (by norm_num : (1/2:ℝ) < 1) ok hok ?_ (hweak c)
    filter_upwards [hx.eventually_const_lt hx₀, hy.eventually_const_lt hy₀] with n hxn hyn
    intro ω hω
    obtain ⟨⟨hconf, hgrid⟩, hcenter⟩ := hω
    have hS : (S c n ω).PosSemidef := by
      simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_conjTranspose_mul_self (fromCols (X c n ω) (Y c n ω))).smul
          (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n:ℝ)⁻¹)
    have hnear : |roots n ω ⟨0,dim n⟩ - e| ≤ r := by
      have hc : |eₙ c n ω-e| < r/2 := lt_of_not_ge hcenter
      have h := abs_sub_le (roots n ω ⟨0,dim n⟩) (eₙ c n ω) e
      change |roots n ω ⟨0,dim n⟩ - eₙ c n ω| ≤ r/2 at hconf
      linarith
    exact ⟨hS, hxn, hyn, hnear, eₙ c n ω, grid n, hconf, hgrid⟩
  have houter : 0 < R₀/8 := by positivity
  refine ⟨boundaryEdge_mass_singleton_eq_zero (ν c) houter mass,
    boundaryEdge_integrableOn_Iic (ν c) houter mass, ?_⟩
  intro r hr hR
  obtain ⟨_, hint⟩ := boundaryEdge_integrableOn_and_integral_le (ν c) mass hr hR
  exact ⟨mass r hr hR, hint.trans_eq (by ring)⟩

end Papers.arxiv_2612_50207
