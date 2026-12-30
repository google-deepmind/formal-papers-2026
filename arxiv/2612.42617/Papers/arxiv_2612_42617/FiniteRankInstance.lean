/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2612_42617.FiniteRankInstanceOracle
public import Papers.arxiv_2612_42617.FiniteRankInstanceConditions
public import Papers.arxiv_2612_42617.InstanceOptimality
public import Papers.arxiv_2612_42617.AllSpectralOptimality

/-! # Spectral instance optimality for a clean covariance with sublinear rank -/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- Adding the irreducible loss converts the quadratic noise contribution
to a linear one in the comparison with the clean oracle. -/
private theorem add_finiteRank_measurementLoss {x c Δ l u g G : ℝ} {oracle risk : ℝ≥0∞}
    (hx : 0 ≤ x) (hc : 0 ≤ c) (hc₁ : c ≤ 1) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hg : 0 ≤ g) (hG : 0 ≤ G) (hΔl : g * c ≤ Δ) (hΔu : Δ ≤ G * c)
    (hlow : ENNReal.ofReal (l * (x + c ^ 2)) ≤ oracle)
    (hupp : risk ≤ ENNReal.ofReal (u * (x + c ^ 2))) :
    ENNReal.ofReal (min l g*(x+c^2)) ≤ oracle ∧ risk ≤ ENNReal.ofReal ((u+G)*(x+c^2)) ∧
    ENNReal.ofReal (min l g*(x+c)) ≤ ENNReal.ofReal Δ + oracle ∧
    ENNReal.ofReal Δ + risk ≤ ENNReal.ofReal ((u+G)*(x+c)) := by
  have hxc : 0 ≤ x+c^2 := by positivity
  have hsq : c^2 ≤ c := by simpa [sq] using mul_le_mul_of_nonneg_left hc₁ hc
  refine ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left ..) hxc)).trans hlow,
    hupp.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hG) hxc)),
    ?_, ?_⟩
  · refine le_trans ?_ (add_le_add (ENNReal.ofReal_le_ofReal hΔl) hlow)
    rw [← ENNReal.ofReal_add (mul_nonneg hg hc) (mul_nonneg hl hxc)]
    apply ENNReal.ofReal_le_ofReal
    calc
      min l g*(x+c) = min l g*c + min l g*x := by ring
      _ ≤ g*c + l*(x+c^2) := add_le_add (mul_le_mul_of_nonneg_right (min_le_right ..) hc)
        (mul_le_mul (min_le_left ..) (le_add_of_nonneg_right (sq_nonneg c)) hx hl)
  · refine (add_le_add (ENNReal.ofReal_le_ofReal hΔu) hupp).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hG hc) (mul_nonneg hu hxc)]
    apply ENNReal.ofReal_le_ofReal
    calc
      G*c + u*(x+c^2) ≤ G*(x+c) + u*(x+c) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) hG)
          (mul_le_mul_of_nonneg_left (add_le_add_right hsq _) hu)
      _ = _ := by ring

/-- For a fixed signal with a two-sided source profile, both the spectral oracle
and the printed estimator have learning risk of order rank/n + c² and excess
risk over the clean oracle of order rank/n + c. Here the rank
counts the positive clean eigenvalues with multiplicity. All constants precede
the dimension, spectrum, signal and noise sequences. -/
theorem growingRank_allSpectralInstanceOptimality (k : ℕ) (σsq : ℝ≥0)
    {a D φlo φhi ℓ H B ν b : ℝ} (ha : 0 < a) (haD : a ≤ D)
    (hφ : 0 < φlo) (hφs : φlo ≤ φhi) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb :
      2 * (2 + Real.sqrt φhi) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      (∀ᶠ n in atTop, φlo ≤ (p n : ℝ)/n ∧ (p n : ℝ)/n ≤ φhi) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => ((Finset.univ.filter fun i => 0 < d n i).card : ℝ)/n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, (∀ i, d n i = 0 ∨ a ≤ d n i ∧ d n i ≤ D) ∧
        ∃ i, 0 < d n i) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      ∀ᶠ n in atTop, ∀ U : Covariance (p n), U*Uᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (U*diagonal (d n)*Uᵀ) (c n) σsq →
          let r := ((Finset.univ.filter fun i => 0 < d n i).card : ℝ)
          let f := thresholdTikhonov (k+1) (A * max (((σsq : ℝ)*r/n)^ν⁻¹) (c n : ℝ)) (b*c n)
          let rate := r/n + (c n : ℝ)^2
          let θ' := rotateFeature U (θ n)
          let oracle := allSpectralInstanceRisk μ (U*diagonal (d n)*Uᵀ) θ' (c n)
          let risk := modelLearningRisk (observedTrainingLaw μ θ') (U*diagonal (d n)*Uᵀ)
            (c n) θ' (spectralEstimator f)
          let Δ := ENNReal.ofReal (measurementLoss (U*diagonal (d n)*Uᵀ) (c n) θ')
          ENNReal.ofReal (C₁*rate) ≤ oracle ∧ oracle ≤ risk ∧ risk ≤ ENNReal.ofReal (C₂*rate) ∧
            ENNReal.ofReal (C₁*(r/n + (c n : ℝ))) ≤ Δ + oracle ∧
            Δ + risk ≤ ENNReal.ofReal (C₂*(r/n + (c n : ℝ))) := by
  obtain ⟨A₀, hA₀, hgeneral⟩ :=
    allSpectralInstanceOptimality_of_effectiveDimension (B := B) (D := D)
    k σsq hφ hφs hℓ hH hσ zero_le_one ha hν hq hb
  let m := min (σsq : ℝ) (ℓ*a^(ν+1)/(D+1)^3)
  let u := max (σsq : ℝ) (B^2/a)
  have hD := ha.trans_le haD
  have hm : 0 < m := lt_min (show 0 < (σsq : ℝ) from hσ) (by positivity)
  have hu : 0 < u := lt_max_of_lt_left (show 0 < (σsq : ℝ) from hσ)
  refine ⟨A₀, hA₀, ?_⟩
  intro A hA
  obtain ⟨C₁, hC₁, C₂, hC₂, hrate⟩ := hgeneral A hA
  let g := a*(ℓ*a^(ν+1)/(D+1)^3)
  have hg : 0 < g := by dsimp [g]; positivity
  refine ⟨min (C₁*m) g, lt_min (mul_pos hC₁ hm) hg, C₂*u+B^2,
    add_pos_of_pos_of_nonneg (mul_pos hC₂ hu) (sq_nonneg _), ?_⟩
  intro p d θ c haspect hc hrank hspec hs
  have h := growingRank_instanceConditions_of_aspect_bounds d c σsq ha haD
    (zero_lt_one.trans hν) hσ hφ haspect hc hrank hspec
  have heff : ∀ᶠ n in atTop, HasEffectiveDimensionBound {d n} 1 a := by
    filter_upwards [hspec] with n hn e he r hr hra
    obtain rfl := Set.mem_singleton_iff.mp he
    simpa only [one_mul] using finiteRank_effectiveDimension ha hn.1 hr hra
  have hrisks := hrate d θ c h.nonnegative h.bounded hs heff h.positive
    h.vanishing h.logarithmic hc haspect
  filter_upwards [hrisks, h.tuning, h.structured, hspec, hs, hc.eventually_le_const zero_lt_one]
    with n hgen ht hstr hdn hsn hcn
  let r := ((Finset.univ.filter fun i => 0 < d n i).card : ℝ)
  have hr : 0 ≤ r/(n : ℝ) := by dsimp [r]; positivity
  have hp := finiteRank_instancePerturbation_bounds (c n) ha hdn.1 hdn.2 hsn hcn
  have hlow : m * (r/n + (c n : ℝ)^2) ≤ (σsq : ℝ)*r/n +
    instancePerturbationRate (d n) (θ n) (c n) := by
    rw [mul_add, mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..) hr)
      ((mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)).trans hp.1)
  have hupp : (σsq : ℝ)*r/n + instancePerturbationRate (d n) (θ n) (c n) ≤
    u * (r/n + (c n : ℝ)^2) := by
    rw [mul_add, mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) hr)
      (hp.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))
  intro U hU μ hμ
  have hn := hgen U hU μ hμ
  dsimp only at hn ⊢
  rw [ht, hstr] at hn
  have hΔ := finiteRank_instanceMeasurementLoss_bounds (c n) ha hdn.1 hdn.2 hsn hcn U hU
  have hbnds := add_finiteRank_measurementLoss hr (c n).val_nonneg hcn
    (mul_pos hC₁ hm).le (mul_pos hC₂ hu).le
    hg.le (sq_nonneg B) hΔ.1 hΔ.2
    ((ENNReal.ofReal_le_ofReal
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlow hC₁.le)).trans hn.1)
    (hn.2.2.trans (ENNReal.ofReal_le_ofReal
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hupp hC₂.le)))
  exact ⟨hbnds.1, hn.2.1, hbnds.2.1, hbnds.2.2⟩

/-- Uniformly bounded positive rank with a fixed spectral gap (Corollary 5.6). -/
theorem finiteRank_allSpectralInstanceOptimality (k K : ℕ) (σsq : ℝ≥0)
    {a D φlo φhi ℓ H B ν b : ℝ} (ha : 0 < a) (haD : a ≤ D)
    (hφ : 0 < φlo) (hφs : φlo ≤ φhi) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb :
      2 * (2 + Real.sqrt φhi) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      (∀ᶠ n in atTop, φlo ≤ (p n : ℝ)/n ∧ (p n : ℝ)/n ≤ φhi) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, (∀ i, d n i = 0 ∨ a ≤ d n i ∧ d n i ≤ D) ∧
        (∃ i, 0 < d n i) ∧ (Finset.univ.filter fun i => 0 < d n i).card ≤ K) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      ∀ᶠ n in atTop, ∀ U : Covariance (p n), U*Uᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (U*diagonal (d n)*Uᵀ) (c n) σsq →
          let r := ((Finset.univ.filter fun i => 0 < d n i).card : ℝ)
          let f := thresholdTikhonov (k+1) (A * max (((σsq : ℝ)*r/n)^ν⁻¹) (c n : ℝ)) (b*c n)
          let rate := r/n + (c n : ℝ)^2
          let θ' := rotateFeature U (θ n)
          let oracle := allSpectralInstanceRisk μ (U*diagonal (d n)*Uᵀ) θ' (c n)
          let risk := modelLearningRisk (observedTrainingLaw μ θ') (U*diagonal (d n)*Uᵀ)
            (c n) θ' (spectralEstimator f)
          let Δ := ENNReal.ofReal (measurementLoss (U*diagonal (d n)*Uᵀ) (c n) θ')
          ENNReal.ofReal (C₁*rate) ≤ oracle ∧ oracle ≤ risk ∧ risk ≤ ENNReal.ofReal (C₂*rate) ∧
            ENNReal.ofReal (C₁*(r/n + (c n : ℝ))) ≤ Δ + oracle ∧
            Δ + risk ≤ ENNReal.ofReal (C₂*(r/n + (c n : ℝ))) := by
  obtain ⟨A₀,hA₀,h⟩ := growingRank_allSpectralInstanceOptimality (B:=B) k σsq
    ha haD hφ hφs hℓ hH hσ hν hq hb
  refine ⟨A₀,hA₀,?_⟩
  intro A hA
  obtain ⟨C₁,h₁,C₂,h₂,hfit⟩ := h A hA
  exact ⟨C₁,h₁,C₂,h₂,fun d θ c haspect hc hs =>
    hfit d θ c haspect hc (rankFraction_tendsto_zero_of_bounded (hs.mono fun _ h => h.2.2))
      (hs.mono fun _ h => ⟨h.1,h.2.1⟩)⟩

/-- Restriction to locally regular filters at a convergent aspect ratio. -/
theorem growingRank_spectralInstanceOptimality (k : ℕ) (M σsq : ℝ≥0)
    {a D φ lo hi ℓ H B ν b : ℝ} (ha : 0 < a) (haD : a ≤ D)
    (hφ : 0 < φ) (hlohi : lo < hi) (hlo : (1 - Real.sqrt φ) ^ 2 < lo)
    (hhi : hi < (1 + Real.sqrt φ) ^ 2) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => ((Finset.univ.filter fun i => 0 < d n i).card : ℝ)/n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, (∀ i, d n i = 0 ∨ a ≤ d n i ∧ d n i ≤ D) ∧
        ∃ i, 0 < d n i) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      ∀ᶠ n in atTop, ∀ U : Covariance (p n), U*Uᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (U*diagonal (d n)*Uᵀ) (c n) σsq →
          let r := ((Finset.univ.filter fun i => 0 < d n i).card : ℝ)
          let f := thresholdTikhonov (k+1) (A * max (((σsq : ℝ)*r/n)^ν⁻¹) (c n : ℝ)) (b*c n)
          let rate := r/n + (c n : ℝ)^2
          let θ' := rotateFeature U (θ n)
          let oracle := instanceSpectralRisk μ (U*diagonal (d n)*Uᵀ) θ' (c n) M lo hi
          let risk := modelLearningRisk (observedTrainingLaw μ θ') (U*diagonal (d n)*Uᵀ)
            (c n) θ' (spectralEstimator f)
          let Δ := ENNReal.ofReal (measurementLoss (U*diagonal (d n)*Uᵀ) (c n) θ')
          f ∈ locallyRegularSpectralClass lo hi M (c n) ∧
            ENNReal.ofReal (C₁*rate) ≤ oracle ∧ oracle ≤ risk ∧ risk ≤ ENNReal.ofReal (C₂*rate) ∧
            ENNReal.ofReal (C₁*(r/n + (c n : ℝ))) ≤ Δ + oracle ∧
            Δ + risk ≤ ENNReal.ofReal (C₂*(r/n + (c n : ℝ))) := by
  obtain ⟨cap,hcap,hbc⟩ := exists_larger_aspect_at_cutoff hb
  obtain ⟨A₀,hA₀,h⟩ := growingRank_allSpectralInstanceOptimality (B := B) k σsq
    ha haD (half_pos hφ) ((half_lt_self hφ).le.trans hcap.le) hℓ hH hσ hν hq hbc
  have hcut : hi < b := by nlinarith [Real.sqrt_nonneg φ, sq_nonneg (Real.sqrt φ)]
  refine ⟨A₀,hA₀,fun A hA => ?_⟩
  obtain ⟨l,hl,u,hu,hr⟩ := h A hA
  refine ⟨l,hl,u,hu,?_⟩
  intro p d θ c haspect hc hrank hd hs
  have hdim := (haspect.eventually_const_le (half_lt_self hφ)).and
    (haspect.eventually_le_const hcap)
  filter_upwards [hr d θ c hdim hc hrank hd hs] with n hn
  intro V hV μ hμ
  obtain ⟨hlow,_,hhigh,hclean,htotal⟩ := hn V hV μ hμ
  have horacle := allSpectralInstanceRisk_le_locallyRegular μ (V*diagonal (d n)*Vᵀ)
    (rotateFeature V (θ n)) (c n) M lo hi
  exact ⟨thresholdTikhonov_mem_locallyRegularSpectralClass _ _ hcut _ _,
    hlow.trans horacle, instanceSpectralRisk_le_thresholdTikhonov _ _ _ _ _ hcut _ _, hhigh,
    hclean.trans (add_le_add le_rfl horacle), htotal⟩

/-- Uniformly bounded rank is a special case of sublinear rank growth. -/
theorem finiteRank_spectralInstanceOptimality (k K : ℕ) (M σsq : ℝ≥0)
    {a D φ lo hi ℓ H B ν b : ℝ} (ha : 0 < a) (haD : a ≤ D)
    (hφ : 0 < φ) (hlohi : lo < hi) (hlo : (1 - Real.sqrt φ) ^ 2 < lo)
    (hhi : hi < (1 + Real.sqrt φ) ^ 2) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, (∀ i, d n i = 0 ∨ a ≤ d n i ∧ d n i ≤ D) ∧
        (∃ i, 0 < d n i) ∧ (Finset.univ.filter fun i => 0 < d n i).card ≤ K) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      ∀ᶠ n in atTop, ∀ U : Covariance (p n), U*Uᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (U*diagonal (d n)*Uᵀ) (c n) σsq →
          let r := ((Finset.univ.filter fun i => 0 < d n i).card : ℝ)
          let f := thresholdTikhonov (k+1) (A * max (((σsq : ℝ)*r/n)^ν⁻¹) (c n : ℝ)) (b*c n)
          let rate := r/n + (c n : ℝ)^2
          let θ' := rotateFeature U (θ n)
          let oracle := instanceSpectralRisk μ (U*diagonal (d n)*Uᵀ) θ' (c n) M lo hi
          let risk := modelLearningRisk (observedTrainingLaw μ θ') (U*diagonal (d n)*Uᵀ)
            (c n) θ' (spectralEstimator f)
          let Δ := ENNReal.ofReal (measurementLoss (U*diagonal (d n)*Uᵀ) (c n) θ')
          f ∈ locallyRegularSpectralClass lo hi M (c n) ∧
            ENNReal.ofReal (C₁*rate) ≤ oracle ∧ oracle ≤ risk ∧ risk ≤ ENNReal.ofReal (C₂*rate) ∧
            ENNReal.ofReal (C₁*(r/n + (c n : ℝ))) ≤ Δ + oracle ∧
            Δ + risk ≤ ENNReal.ofReal (C₂*(r/n + (c n : ℝ))) := by
  obtain ⟨A₀,hA₀,h⟩ := growingRank_spectralInstanceOptimality (B:=B) k M σsq
    ha haD hφ hlohi hlo hhi hℓ hH hσ hν hq hb
  refine ⟨A₀,hA₀,?_⟩
  intro A hA
  obtain ⟨C₁,h₁,C₂,h₂,hfit⟩ := h A hA
  exact ⟨C₁,h₁,C₂,h₂,fun d θ c haspect hc hs =>
    hfit d θ c haspect hc (rankFraction_tendsto_zero_of_bounded (hs.mono fun _ h => h.2.2))
      (hs.mono fun _ h => ⟨h.1,h.2.1⟩)⟩

open Asymptotics in
/-- Precision requirements for preserving the order of the rank/n rate.
Here c is the per-coordinate measurement variance. -/
theorem finiteRank_precision_thresholds (rank : ℕ → ℕ) (c : ℕ → ℝ≥0) :
    let x := fun n : ℕ => (rank n : ℝ)/n
    ((fun n => x n + (c n : ℝ)^2) =O[atTop] x ↔
      (fun n => (c n : ℝ)) =O[atTop] (fun n => Real.sqrt (x n))) ∧
    ((fun n => x n + (c n : ℝ)) =O[atTop] x ↔ (fun n => (c n : ℝ)) =O[atTop] x) := by
  intro x
  have hx (n) : 0 ≤ x n := by dsimp [x]; positivity
  have hbase := isBigO_refl x atTop
  have hadd (s : ℕ → ℝ) : (fun n => x n + s n) =O[atTop] x ↔ s =O[atTop] x := by
    constructor
    · intro h
      simpa using h.sub hbase
    · exact fun h => hbase.add h
  refine ⟨(hadd _).trans ⟨?_, ?_⟩, hadd _⟩
  · intro h
    simpa only [Real.sqrt_sq (c _).coe_nonneg] using h.sqrt (Eventually.of_forall hx)
  · intro h
    simpa only [Real.sq_sqrt (hx _)] using h.pow 2

end Papers.arxiv_2612_42617
