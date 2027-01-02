/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianUniformFullRoot
public import Papers.arxiv_2612_50207.CompactRootSeparation
public import Papers.arxiv_2612_50207.GaussianPosteriorCoupling
import Mathlib.Tactic

/-! # Sample bounds on compact sets of separated penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

variable (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
    (μ : ∀ n, EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n + 1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ)/n) atTop (𝓝 k))

include hu hv hρ hi hl hg hk hp hq

/-- At bounded aspect ratios one constant bounds the norm of the empirical Gram
matrix under both centering conventions with probability tending to one. -/
theorem gaussian_paired_gram_norm_bound :
    ∃ B > (0 : ℝ), Tendsto (fun n ↦ P n {ω | ∃ c : Bool,
      B < ‖empiricalGram (ccaAnalysisRows (R n) (μ n) c ω)‖}) atTop (𝓝 0) := by
  let D := g+k+1
  have hD : 0 < D := by dsimp [D]; positivity
  let B := (gaussianDesignBound D 2)^2
  have hB : 0 < B := by dsimp [B, gaussianDesignBound]; positivity
  refine ⟨B, hB, ?_⟩
  let V n i (ω : Ω n) := R n i ω - μ n
  have hV n := (hi n).comp (fun _ z ↦ z - μ n) (fun _ ↦ by fun_prop)
  have hL n i : HasLaw (V n i) (multivariateGaussian 0 (covariance ρ (u n) (v n))) (P n) :=
    (gaussian_shift_to_zero (μ n) _).fun_comp_hasLaw (hl n i)
  have hd := (hp.add hq).eventually_lt_const (show g+k < D by dsimp [D]; linarith)
  apply (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) _)).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
    (.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [hd, eventually_gt_atTop (0 : ℕ)] with n hdim hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  change ((p n+1 : ℕ) : ℝ)/n + ((q n+1 : ℕ) : ℝ)/n < D at hdim
  rw [← add_div, div_lt_iff₀ hn'] at hdim
  have hj : (Fintype.card (Fin (p n+1) ⊕ Fin (q n+1)) : ℝ) ≤ D*n := by
    simpa only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] using hdim.le
  have ht := gaussian_sampleCovariance_tail
    (posterior_spherical_covariance_posSemidef (u n) (v n) ρ (hu n) (hv n) hρ.le)
    hn (V n) (hV n) (hL n) hD.le hj (covariance_norm_le_two (u n) (v n) (hu n) (hv n) hρ.le)
  apply le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ht
  rintro ω ⟨c, hc⟩
  change B < ‖empiricalGram (rowData (V n) ω)‖ ∨ B < ‖empiricalGram (sampleCenter n * rowData (V n) ω)‖
  cases c with
  | false => exact Or.inl hc
  | true =>
    apply Or.inr
    change B < ‖empiricalGram (sampleCenter n * rowData (R n) ω)‖ at hc
    have hshift : rowData (R n) ω = Matrix.of (fun i j ↦ rowData (V n) ω i j + μ n j) := by
      ext i j
      change R n i ω j = (R n i ω j - μ n j) + μ n j
      abel
    rwa [hshift, sampleCenter_add_mean hn] at hc

/-- If the limiting outlier lies at least `d` above the bulk edge on a compact
penalty set, the sample gap there is at least `d/4` and the empirical Gram norm
is bounded, jointly for known means and sample centering with probability
tending to one. -/
theorem gaussian_paired_gram_and_gap_on_compact
    (hFSW : FanSunWangGOEPolynomialConvergence)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {d : ℝ} (hd : 0 < d)
    (hsep : ∀ z ∈ K, d ≤ fullRootLimit g k ρ z - (candidateEdgeValues g k z).1) :
    let dim (n : ℕ) : 2 ≤ Fintype.card (Fin (p n+1) ⊕ Fin (q n+1)) := by simp; omega
    ∃ B > (0 : ℝ), Tendsto (fun n ↦ P n {ω | ∃ (c : Bool) (z : ℝ × ℝ), z ∈ K ∧
      (B < ‖empiricalGram (ccaAnalysisRows (R n) (μ n) c ω)‖ ∨
       leadingRidgeGap (dim n) z.1 z.2 (empiricalGram (ccaAnalysisRows (R n) (μ n) c ω)) < d/4)})
      atTop (𝓝 0) := by
  classical
  intro dim
  obtain ⟨B, hB, hGram⟩ := gaussian_paired_gram_norm_bound P R μ u v hu hv hρ hi hl hg hk hp hq
  refine ⟨B, hB, ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  let S c n (ω : Ω n) := empiricalGram (ccaAnalysisRows (R n) (μ n) c ω)
  let gap c n (ω : Ω n) (z : ℝ × ℝ) := leadingRidgeGap (dim n) z.1 z.2 (S c n ω)
  have bulkRatio {a : ℕ → ℕ} {b : ℝ}
      (h : Tendsto (fun n ↦ ((a n+1 : ℕ) : ℝ)/n) atTop (𝓝 b)) :
      Tendsto (fun n ↦ (a n : ℝ)/n) atTop (𝓝 b) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_right, sub_zero] using
      h.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  obtain ⟨F, hF⟩ := gaussian_paired_exterior_limits_of_fanSunWang hFSW P R μ u v hu hv hρ hi hl
  have point (c : Bool) (z : ℝ × ℝ) (hz : z ∈ K) :
      Tendsto (fun n ↦ (P n).real {ω | gap c n ω z < d/2}) atTop (𝓝 0) := by
    obtain ⟨hx,hy⟩ := hpos z hz
    let e := (candidateEdgeValues g k z).1
    let s := fullRootLimit g k ρ z
    have hds : d ≤ s-e := hsep z hz
    have hsup : scalarCriticalSquaredCorrelation g k z.1 z.2 (stationaryPoint g k z) < ρ^2 := by
      by_contra! hsub
      have heq : s = e := congrArg (scalarSpectral g k z.1 z.2) (performanceCoordinate_eq_stationary hsub)
      linarith
    obtain ⟨hw, hr⟩ := performanceCoordinate_outlier_spec hg hk hx hy hsup
    obtain ⟨_,hneg,_⟩ := outlier_schur_signs hg hk hx hy hw hr
    let low c n (ω : Ω n) := selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE (dim n)) (S c n ω)
    let second c n (ω : Ω n) := selectedRidgeRoot z.1 z.2 ((1 : Fin 2).castLE (dim n)) (S c n ω)
    let bad (a : ℝ) n := {ω : Ω n | low c n ω ≤ a ∨ a ≤ second c n ω}
    have test (a : ℝ) (hea : e < a) (has : a < s) :
        Tendsto (fun n ↦ (P n).real (bad a n)) atTop (𝓝 0) :=
      ((hF hg hk hx hy (bulkRatio hp) (bulkRatio hq) a hea c).2.2.root_count
        (hneg a hea has) (fun n ↦ IsUnit.of_mul_eq_one_right _ (F.orthogonal n)) hx hy dim).2
    let a := e + d/4
    let b := e + 3*d/4
    have ha := test a (by dsimp [a]; linarith) (by dsimp [a]; linarith)
    have hb := test b (by dsimp [b]; linarith) (by dsimp [b]; linarith)
    have hab := ha.add hb
    rw [zero_add] at hab
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hab (fun _ ↦ measureReal_nonneg)
    intro n
    apply (measureReal_mono (μ := P n) (s₂ := bad a n ∪ bad b n) ?_ (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
    intro ω hω
    change low c n ω - second c n ω < d/2 at hω
    change (low c n ω ≤ a ∨ a ≤ second c n ω) ∨ low c n ω ≤ b ∨ b ≤ second c n ω
    by_cases h₂ : a ≤ second c n ω
    · exact Or.inl (Or.inr h₂)
    · apply Or.inr ∘ Or.inl
      change low c n ω ≤ e + 3*d/4
      have hsmall : second c n ω < e+d/4 := lt_of_not_ge h₂
      linarith only [hω,hsmall]
  obtain ⟨z₀,h₀,hmin⟩ := hK.exists_isMinOn hne (continuous_fst.min continuous_snd).continuousOn
  let ℓ := min z₀.1 z₀.2
  have hℓ : 0 < ℓ := lt_min (hpos z₀ h₀).1 (hpos z₀ h₀).2
  have floor (z : ℝ × ℝ) (hz : z ∈ K) : ℓ ≤ z.1 ∧ ℓ ≤ z.2 := le_min_iff.mp (hmin hz)
  let bad (c : Bool) n := {ω : Ω n | ∃ z ∈ K, d/4 < d/2 - gap c n ω z}
  have hbad (c : Bool) : Tendsto (fun n ↦ P n (bad c n)) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) _)).mp
    apply compact_uniform_error_of_lipschitz P K hK (fun n ω z ↦ d/2-gap c n ω z)
      (fun _ ↦ univ) (fun _ ↦ MeasurableSet.univ.nullMeasurableSet) (by simp)
      (C := 2/ℓ) (by positivity) _ _ (d/4) (by positivity)
    · intro n ω _ z hz w hw
      have hS := empiricalGram_posSemidef (ccaAnalysisRows (R n) (μ n) c ω)
      have h₁ := selectedRidgeRoot_sub_le_relative (S c n ω) hS ((0 : Fin 2).castLE (dim n))
        hℓ (floor w hw) (floor z hz)
      have h₂ := selectedRidgeRoot_sub_le_relative (S c n ω) hS ((1 : Fin 2).castLE (dim n))
        hℓ (floor z hz) (floor w hw)
      rw [dist_comm w z] at h₁
      change d/2-(_-_) ≤ d/2-(_-_) + 2/ℓ*dist z w
      rw [show 2/ℓ*dist z w = dist z w/ℓ + dist z w/ℓ by ring]
      linarith only [h₁,h₂]
    · intro z hz t ht
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (point c z hz)
        (fun _ ↦ measureReal_nonneg)
      intro n
      apply measureReal_mono _ (measure_ne_top _ _)
      intro ω hω
      change t < d/2-gap c n ω z at hω
      change gap c n ω z < d/2
      linarith
  have hlim := hGram.add ((hbad false).add (hbad true))
  simp only [zero_add] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
  intro n
  let big := {ω : Ω n | ∃ c, B < ‖S c n ω‖}
  apply (measure_mono (t := big ∪ (bad false n ∪ bad true n)) ?_).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
  rintro ω ⟨c,z,hz,he|he⟩
  · exact Or.inl ⟨c, he⟩
  · have hmem : ω ∈ bad c n := ⟨z, hz, by change gap c n ω z < d/4 at he; linarith⟩
    cases c
    · exact Or.inr (Or.inl hmem)
    · exact Or.inr (Or.inr hmem)

end Papers.arxiv_2612_50207.SphericalDesign
