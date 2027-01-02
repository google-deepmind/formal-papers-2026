/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurWeightedExterior
public import Papers.arxiv_2612_50207.SchurWeightedMoving
public import Papers.arxiv_2612_50207.GaussianNoiseEdgeFromGOE
import Mathlib.Tactic

/-! # Exterior identification on the restored Gaussian bulk designs -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory
open scoped Topology Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- On either restored Gaussian design the covariance-weighted limiting measure
determines the exterior Dyson matrix. The penalties may vary with sample size. -/
theorem PairedBulkRestoration.schurWeightedExterior_of_FSW {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (Fin (p n+1) ⊕ Fin (q n+1)) ℝ} {ρ g k x y : ℝ}
    (B : PairedBulkRestoration P T ρ) (hFSW : FanSunWangGOEPolynomialConvergence)
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n:ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n:ℝ)/n) atTop (𝓝 k))
    (c : Bool) (xn yn : ℕ → ℝ) (hxn : Tendsto xn atTop (𝓝 x)) (hyn : Tendsto yn atTop (𝓝 y))
    (μ : VectorMeasure ℝ Two)
    (hweak : HasRidgeMatrixWeakLimit P (fun n ω ↦ bulkGram n (B.noise c n ω)) xn yn μ)
    (hsupp : ∀ᵐ z ∂μ.variation, z ≤ (candidateEdgeValues g k (x,y)).1)
    {t : ℝ} (ht : (candidateEdgeValues g k (x,y)).1 < t) :
    let u := exteriorTracePair g k x y t
    dysonTraceMatrix t u.1 u.2 = dysonCoefficient t + dysonCoefficient t *
      (-(∫ᵛ z, (t-z)⁻¹ ∂•μ)) * dysonCoefficient t := by
  let e := (candidateEdgeValues g k (x,y)).1
  let η := (min t 1 - e)/2
  have he₁ : e < 1 := (candidateEdge_le_gaussianNoiseBound hg hk hx hy).trans_lt
    (sub_lt_self _ (B.noise_margin_at_one hg hk hx hy hp hq).1)
  have hm : e < min t 1 := lt_min ht he₁
  have hη : 0 < η := half_pos (sub_pos.mpr hm)
  have hcut : e+η < min t 1 := by dsimp only [η]; linarith only [hm]
  have htcut := hcut.trans_le (min_le_left t 1)
  have hone := hcut.trans_le (min_le_right t 1)
  have hstandard := ((hFSW.ambientTranslatedLimits hg hk).shiftedPencilMoments
    (x := x) (y := y) hg hk).upperEdge hg hk hx hy
  have htail := B.noise_edge_of_standard hg hk hx hy hp hq hstandard c η hη
  have hmargin (s : ℝ) : Tendsto
      (fun n ↦ P n {ω | ¬BulkExterior n x y s (s-(e+η)) (B.noise c n ω)}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    intro ω hbad hgood
    apply hbad
    intro j
    have hj := hgood j
    change _ + (s-(e+η)) ≤ s
    dsimp only [e]
    linarith only [hj]
  have hentry := B.effective_trace_of_noise_margin hg hk hx hy hp hq c
    (sub_pos.mpr hone) (hmargin 1) (by linarith only [htcut]) ht
  have htpos := (candidateEdgeValues_spec (p := (x,y)) hg hk hx hy).1.1.trans ht
  obtain ⟨ζ,hζ,hgap,heff⟩ := B.exterior_effective_moving hg hk hx hy hp hq c
    htpos (sub_pos.mpr htcut) xn yn hxn hyn (hmargin t) hentry
  exact schurWeightedExterior_identification P (B.noise c) xn yn μ _ (bulkRowCount_div_tendsto_one c)
    ((hxn.eventually_const_lt hx).and (hyn.eventually_const_lt hy)) hweak ht hζ hgap hsupp heff

end Papers.arxiv_2612_50207.SphericalDesign
