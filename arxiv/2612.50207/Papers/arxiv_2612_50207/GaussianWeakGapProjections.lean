/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FittedSignalProjection
public import Papers.arxiv_2612_50207.GaussianMovingSchur
public import Papers.arxiv_2612_50207.GaussianUniformFullRoot
public import Papers.arxiv_2612_50207.SchurInverseTraceBound
import Mathlib.Tactic

/-! # The two fitted signal coefficients when the limiting root is close to the edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology MatrixOrder

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "X" n => Fin (p n + 1)
local notation "Y" n => Fin (q n + 1)
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- On a compact set of positive penalties, the sum of the two squared signal coefficients
is bounded by C√δ with probability tending to one wherever the limiting outlier gap is at
most δ/2. The constants are independent of δ. The probability bound includes both centerings
and every normalized leading direction. The supremum of the positive excess converges to
zero in probability for each fixed small positive δ. -/
theorem gaussian_paired_weak_gap_signal_projection_bound
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (X n)) (v : ∀ n, EuclideanSpace ℝ (Y n))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1 : ℕ) : ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : K ⊆ Ioi 0 ×ˢ Ioi 0) :
    let dim := fun n : ℕ ↦ (by simp only [Fintype.card_sum, Fintype.card_fin]; omega :
      2 ≤ Fintype.card (J n))
    let S := fun c n (ω : Ω n) ↦ empiricalGram (ccaAnalysisRows (R n) (μ n) c ω)
    let W := fun δ ↦ {z ∈ K | fullRootLimit g k ρ z - (candidateEdgeValues g k z).1 ≤ δ/2}
    let energy := fun n (w : (J n) → ℝ) ↦
      ((u n).ofLp ⬝ᵥ (w ∘ Sum.inl))^2 + ((v n).ofLp ⬝ᵥ (w ∘ Sum.inr))^2
    ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      (Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ W δ ∧ ∃ w,
        IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w ∧ C*√δ ≤ energy n w})
        atTop (𝓝 0)) ∧
      TendsToZeroInProbability P (fun n ω ↦ ⨆ c : Bool, ⨆ z : W δ,
        ⨆ w : {w // IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z.1 w},
          max (energy n w.1 - C*√δ) 0) := by
  intro dim S W energy
  obtain ⟨A,B,hA,hB,huA,hvB,hSchur⟩ :=
    gaussian_paired_schur_at_edge_add_of_fanSunWang hFSW P R μ u v hu hv hρ hi hl hg hk hp hq
  obtain ⟨b,hb,δ₀,hδ₀,lower⟩ := (hSchur K hK hpos).2
  have root := (gaussian_paired_full_root_uniform_on_compacts_of_fanSunWang
    hFSW P R μ u v hu hv hρ hi hl hg hk hp hq hK (fun _ hz ↦ hpos hz)).1
  refine ⟨3/b,by positivity,δ₀,hδ₀,?_⟩
  intro δ hδ
  let edge := fun z ↦ (candidateEdgeValues g k z).1
  let s := fullRootLimit g k ρ
  let L := fun c n (ω : Ω n) (z : ℝ × ℝ) ↦
    selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE (dim n)) (S c n ω)
  let H := fun c n (ω : Ω n) (z : ℝ × ℝ) ↦ signalSchurComplement (empiricalShiftedBlocks
    (ccaAnalysisRows (R n) (μ n) c ω) z.1 z.2 (edge z+δ) (frame (A n) (B n)) (order (p n) (q n)))
  let fit := fun c n (ω : Ω n) z w ↦ IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w
  let bad n := {ω : Ω n | ∃ c z, z ∈ W δ ∧ ∃ w, fit c n ω z w ∧ 3/b*√δ ≤ energy n w}
  have hr : 0 < √δ := Real.sqrt_pos.mpr hδ.1
  have tail : Tendsto (fun n ↦ P n (bad n)) atTop (𝓝 0) := by
    have both := (root (δ/2) (half_pos hδ.1)).add (lower δ hδ)
    rw [zero_add] at both
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds both (fun _ ↦ zero_le)
    intro n
    apply (measure_mono ?_).trans (measure_union_le _ _)
    rintro ω ⟨c,z,hz,w,hw,hlarge⟩
    by_cases hroot : δ/2 ≤ |L c n ω z - s z|
    · exact Or.inl ⟨c,z,hz.1,hroot⟩
    by_cases hlow : (b*√δ) • (1 : Two) ≤ H c n ω z
    · exfalso
      have herr := abs_lt.mp (lt_of_not_ge hroot)
      have hes : edge z ≤ s z := Real.le_sqrt_of_sq_le
        (candidateEdge_sq_le_scalarSpectralSq hg hk (hpos hz.1).1 (hpos hz.1).2
          (performanceCoordinate_spec (ρ := ρ) hg hk (hpos hz.1).1 (hpos hz.1).2).1)
      have hgap : s z - edge z ≤ δ/2 := hz.2
      have ht : L c n ω z < edge z + δ := by linarith only [herr.2,hgap]
      have hdist : edge z + δ - L c n ω z < 3*δ/2 := by linarith only [herr.1,hes]
      have hproj : energy n w ≤ (edge z + δ - L c n ω z) * ((H c n ω z)⁻¹).trace :=
        (empirical_signal_projection_bound (ccaAnalysisRows (R n) (μ n) c ω)
          (A n) (B n) (u n) (v n) ρ (hA n) (hB n) (huA n) (hvB n)
          (hpos hz.1).1 (hpos hz.1).2 hw ht).2.1
      have htr := two_trace_inv_le_of_scalar_lower (mul_pos hb hr) hlow
      apply hlarge.not_gt
      calc
        energy n w ≤ (edge z + δ - L c n ω z) * (2/(b*√δ)) :=
          hproj.trans (mul_le_mul_of_nonneg_left htr (sub_nonneg.mpr ht.le))
        _ < (3*δ/2) * (2/(b*√δ)) := mul_lt_mul_of_pos_right hdist (by positivity)
        _ = (3*(√δ)^2/2) * (2/(b*√δ)) := by rw [Real.sq_sqrt hδ.1.le]
        _ = 3/b*√δ := by field_simp [hb.ne',hr.ne']
    · exact Or.inr ⟨c,z,hz.1,hz.2,hlow⟩
  refine ⟨tail,?_⟩
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tail (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω hlarge
  by_contra hgood
  have upper (c : Bool) (z : W δ) (w : {w // fit c n ω z.1 w}) :
      max (energy n w.1 - 3/b*√δ) 0 ≤ 0 := by
    have h := lt_of_not_ge (fun hh ↦ hgood ⟨c,z.1,z.2,w.1,w.2,hh⟩)
    exact max_le (sub_nonpos.mpr h.le) le_rfl
  change ε ≤ |⨆ c : Bool, ⨆ z : W δ, ⨆ w : {w // fit c n ω z.1 w},
    max (energy n w.1 - 3/b*√δ) 0| at hlarge
  rw [abs_of_nonneg (Real.iSup_nonneg fun c ↦ Real.iSup_nonneg fun z ↦
    Real.iSup_nonneg fun w ↦ le_max_right _ _)] at hlarge
  exact hε.not_ge (hlarge.trans (Real.iSup_le (fun c ↦ Real.iSup_le
    (fun z ↦ Real.iSup_le (upper c z) le_rfl) le_rfl) le_rfl))

end Papers.arxiv_2612_50207.SphericalDesign
