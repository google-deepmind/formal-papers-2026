/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianUniformFullRoot
public import Papers.arxiv_2612_50207.SmoothFullRootLimit
public import Papers.arxiv_2612_50207.LogRootSupport
public import Papers.arxiv_2612_50207.CompactSupportingSlopes
public import Papers.arxiv_2612_50207.CompactPositiveLog
public import Papers.arxiv_2612_50207.SphericalScoreVariances
import Mathlib.Tactic

/-! # Uniform limits of the two fitted-score variances in Proposition A.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped Topology

/-- A leading direction has unit norm in the ridge metric and satisfies the pencil
equation for the largest root. At a tie this admits every normalized vector in its eigenspace. -/
def IsNormalizedLeadingRidgeDirection {p q : ℕ}
    (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (dim : 2 ≤ Fintype.card (Fin p ⊕ Fin q))
    (z : ℝ × ℝ) (w : (Fin p ⊕ Fin q) → ℝ) : Prop :=
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ z.1 z.2
  w ⬝ᵥ (B *ᵥ w) = 1 ∧
    ridgeCrossMatrix S *ᵥ w = selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE dim) S • (B *ᵥ w)

/-- The selected ridge fit is among the normalized leading directions at each positive pair. -/
theorem selectedRidgeDirection_isNormalizedLeading {p q : ℕ}
    (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (hS : S.PosSemidef)
    (dim : 2 ≤ Fintype.card (Fin p ⊕ Fin q)) {z : ℝ × ℝ} (hx : 0 < z.1) (hy : 0 < z.2) :
    IsNormalizedLeadingRidgeDirection S dim z
      (selectedRidgeDirection z.1 z.2 ((0 : Fin 2).castLE dim) S) := by
  let j := (0 : Fin 2).castLE dim
  obtain ⟨F, hr, hw⟩ := selectedRidgeBasis_spec S hS hx hy
  exact ⟨by simpa only [hw, eq_self, ite_true] using F.orth j j,
    by simpa only [hw, hr] using F.eigen j⟩

namespace SphericalDesign

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "I" n => Fin (p n + 1) ⊕ Fin (q n + 1)
local notation "U" => Set.prod (Ioi (0 : ℝ)) (Ioi (0 : ℝ))

/-- The variances of the two scores on a fresh observation converge to the negative
penalty derivatives of the log limiting root, uniformly over a compact positive penalty
set, both centering conventions (divisor n), and all normalized leading directions.
The first conclusion controls the probability of any violation, the second the supremum error. -/
theorem gaussian_paired_score_variances_uniform_on_compacts_of_fanSunWang
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (I n)) (μ : ∀ n, EuclideanSpace ℝ (I n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n + 1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2) :
    let dim := fun n : ℕ ↦ (by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega : 2 ≤ Fintype.card (I n))
    let S := fun c n (ω : Ω n) ↦ empiricalGram (ccaAnalysisRows (R n) (μ n) c ω)
    let f := fun z ↦ Real.log (fullRootLimit g k ρ z)
    let err := fun (n : ℕ) (z : ℝ × ℝ) (w : (I n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      let M := scoreCovariance H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
      max |M 0 0 - (-deriv (fun x ↦ f (x,z.2)) z.1)| |M 1 1 - (-deriv (fun y ↦ f (z.1,y)) z.2)|
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
        IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w ∧ ε ≤ err n z w}) atTop (𝓝 0)) ∧
      TendsToZeroInProbability P (fun n ω ↦ ⨆ c : Bool, ⨆ z : K,
        ⨆ w : {w // IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w}, err n z w) := by
  intro dim S f err
  let s := fullRootLimit g k ρ
  let L (c : Bool) (n : ℕ) (ω : Ω n) (z : ℝ × ℝ) :=
    selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE (dim n)) (S c n ω)
  have smooth (z : ℝ × ℝ) (hz : z ∈ U) : ContDiffAt ℝ 1 f z :=
    (fullRootLimit_contDiffAt_one hg hk hz.1 hz.2).2
  have tail (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
        IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w ∧ ε ≤ err n z w}) atTop (𝓝 0) := by
    obtain ⟨J,hJ,hJU,hKJ,η,hη,hslopes⟩ :=
      compact_supporting_slopes_estimate hK (fun z hz ↦ hpos z hz) smooth hε
    have hcont : ContinuousOn s J := fun z hz ↦
      (fullRootLimit_continuousAt hg hk (hJU hz).1 (hJU hz).2).continuousWithinAt
    have hspos (z : ℝ × ℝ) (hz : z ∈ J) : 0 < s z :=
      (scalar_dyson_solution hg hk (hJU hz).1 (hJU hz).2
        (performanceCoordinate_spec (ρ := ρ) hg hk (hJU hz).1 (hJU hz).2).1).1
    obtain ⟨δ,hδ,hlog⟩ := exists_uniform_pos_log_of_isCompact hJ hcont hspos hη
    have hroot : Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ J ∧ δ ≤ |L c n ω z - s z|})
        atTop (𝓝 0) :=
      (gaussian_paired_full_root_uniform_on_compacts_of_fanSunWang
        hFSW P R μ u v hu hv hρ hi hl hg hk hp hq hJ (fun _ hz ↦ hJU hz)).1 δ hδ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hroot (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    rintro ω ⟨c,z,hz,w,hw,hbad⟩
    by_contra h
    have close (t : ℝ × ℝ) (ht : t ∈ J) := hlog (L c n ω) t ht
      (lt_of_not_ge fun he ↦ h ⟨c,t,ht,he⟩)
    let a := ‖toLp 2 (w ∘ Sum.inl)‖^2
    let b := ‖toLp 2 (w ∘ Sum.inr)‖^2
    let F := fun t ↦ Real.log (L c n ω t)
    have support (t : ℝ × ℝ) (ht : t ∈ U) :
        F z + (-a)*(t.1-z.1) + (-b)*(t.2-z.2) ≤ F t := by
      have hi' := (log_leadingRidgeRoot_support (S c n ω) (empiricalGram_posSemidef _) (dim n)
        ht.1 ht.2 (close z (hKJ hz)).1 hw.1 hw.2).2
      change F z - (t.1-z.1)*a - (t.2-z.2)*b ≤ F t at hi'
      linarith only [hi']
    obtain ⟨hx,hy⟩ := hslopes F (fun t ht ↦ (close t ht).2) z hz (-a) (-b) support
    obtain ⟨hxx,hyy⟩ := scoreCovariance_diagonal ρ (u n) (v n) w
    apply (not_le_of_gt ?_) hbad
    dsimp only [err]
    rw [hxx,hyy]
    change max |a - (-_)| |b - (-_)| < ε
    have reflect (x d : ℝ) (hh : |-x - d| < ε) : |x - (-d)| < ε := by
      rwa [show x - (-d) = -(-x - d) by ring, abs_neg]
    exact max_lt (reflect _ _ hx) (reflect _ _ hy)
  refine ⟨tail, ?_⟩
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tail _ (half_pos hε))
    (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω hω
  by_contra h
  have bound (c : Bool) (z : K)
      (w : {w // IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w}) :
      err n z w ≤ ε/2 := (lt_of_not_ge fun he ↦ h ⟨c,z,z.2,w,w.2,he⟩).le
  have nn (z : ℝ × ℝ) (w : (I n) → ℝ) : 0 ≤ err n z w :=
    (abs_nonneg _).trans (le_max_left _ _)
  change ε ≤ |⨆ c : Bool, ⨆ z : K,
    ⨆ w : {w // IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w}, err n z w| at hω
  have hnn : 0 ≤ ⨆ c : Bool, ⨆ z : K,
      ⨆ w : {w // IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w}, err n z w :=
    Real.iSup_nonneg fun c ↦ Real.iSup_nonneg fun z ↦ Real.iSup_nonneg fun w ↦ nn z w
  rw [abs_of_nonneg hnn] at hω
  exact (half_lt_self hε).not_ge (hω.trans (Real.iSup_le (fun c ↦
    Real.iSup_le (fun z ↦ Real.iSup_le (bound c z) (half_pos hε).le) (half_pos hε).le)
    (half_pos hε).le))

end SphericalDesign
end Papers.arxiv_2612_50207
