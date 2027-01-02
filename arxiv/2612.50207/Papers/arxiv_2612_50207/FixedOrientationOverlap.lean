/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FixedOrientationGaussianRows
public import Papers.arxiv_2612_50207.TrueOverlapOracle
public import Papers.arxiv_2612_50207.OracleScoreRotation
public import Papers.arxiv_2612_50207.OracleScoreIdentity
import Mathlib.Tactic

/-! # Oracle directional alignments at fixed population directions -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set SphericalDesign WithLp
open scoped RealInnerProductSpace Topology

variable {n p q : ℕ}
local notation "D" => SphericalSample n p q
local notation "Θ" => SphericalParameters p q
local notation "K[" n "," p "," q "," ρ "]" => sphericalSamplingKernel n p q ρ
local notation "J[" n "," p "," q "," ρ "]" =>
  dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)
local notation "pen[" a "," n "," ρ "]" => oracleRidgePenalty (((a+1 : ℕ) : ℝ)/(n : ℕ)) ρ
local notation "G[" d "]" => empiricalGram (fun i ↦ WithLp.ofLp (d i))
local notation "rot[" A "," B "]" => toEuclideanCLM (𝕜 := ℝ) (frame A B)ᵀ

private theorem block_alignment_rotate {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : Aᵀ * A = 1) (a b : Fin k → ℝ) (u v : EuclideanSpace ℝ (Fin k))
    (s : ℝ) (hs : s = 1 ∨ s = -1) (hu : Aᵀ *ᵥ u.ofLp = v.ofLp)
    (ha : A *ᵥ b = s • a) :
    ⟪normalize (toLp 2 b), v⟫ ^ 2 = ⟪normalize (toLp 2 a), u⟫ ^ 2 := by
  obtain ⟨hd, hn⟩ := two_score_dots A hA a b _ _ s hs hu ha
  rw [← sq_dot_div_eq_normalized_inner_sq, ← sq_dot_div_eq_normalized_inner_sq, hd, hn]
  rcases hs with rfl | rfl <;> simp

/-- Rotating each view and its population direction preserves both squared alignments
at a simple leading root, for the original selected ridge coefficients. -/
theorem sphericalOracleSquaredOverlaps_rotate (ρ : ℝ)
    (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ) (B : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (d : D) (c : Bool) (θ θ' : Θ)
    (hu : Aᵀ *ᵥ θ.1.val.ofLp = θ'.1.val.ofLp) (hv : Bᵀ *ᵥ θ.2.val.ofLp = θ'.2.val.ofLp)
    (hx : 0 < pen[p,n,ρ]) (hy : 0 < pen[q,n,ρ])
    (hg : 0 < sphericalOracleFitGap n p q ρ (sphericalAnalysisSample c d)) :
    sphericalOracleSquaredOverlaps n p q ρ
      (sphericalAnalysisSample c (fun i ↦ rot[A,B] (d i))) θ' =
      sphericalOracleSquaredOverlaps n p q ρ (sphericalAnalysisSample c d) θ := by
  let z := sphericalAnalysisSample c d
  let z' := sphericalAnalysisSample c (fun i ↦ rot[A,B] (d i))
  let w := sphericalOracleDirection n p q ρ z
  let w' := sphericalOracleDirection n p q ρ z'
  have dim : 2 ≤ Fintype.card (Fin (p+1) ⊕ Fin (q+1)) := by simp; omega
  obtain ⟨s, hs, hw⟩ := (ridge_roots_direction_orthogonal G[z] (empiricalGram_posSemidef _)
    A B hA hB dim hx hy).2 hg
  have he : frame A B *ᵥ w' = s • w := by
    change frame A B *ᵥ selectedRidgeDirection _ _ _ G[z'] = _
    rw [show G[z'] = (frame A B)ᵀ * G[z] * frame A B from analyzed_gram_rotate _ _ _ _]
    exact hw
  simp only [frame, fromBlocks_mulVec, zero_mulVec, zero_add, add_zero] at he
  apply Prod.ext
  · exact block_alignment_rotate A hA (w ∘ Sum.inl) (w' ∘ Sum.inl) _ _ s hs hu
      (funext fun i ↦ congrFun he (Sum.inl i))
  · exact block_alignment_rotate B hB (w ∘ Sum.inr) (w' ∘ Sum.inr) _ _ s hs hv
      (funext fun i ↦ congrFun he (Sum.inr i))

attribute [local irreducible] sphericalOracleSquaredOverlaps

private theorem measurable_analyzed_oracle_overlaps (n p q : ℕ) (ρ : ℝ) (c : Bool) :
    Measurable (fun z : SphericalSample n p q × SphericalParameters p q ↦
      sphericalOracleSquaredOverlaps n p q ρ (sphericalAnalysisSample c z.1) z.2) :=
  (measurable_sphericalOracleSquaredOverlaps n p q ρ).comp
    (((measurable_sphericalAnalysisSample n p q c).comp measurable_fst).prodMk measurable_snd)

private theorem overlap_test_set {V : Type*} [MeasurableSpace V] (μ : Measure V)
    (O : V → ℝ × ℝ) (hO : Measurable O) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    (∫ z, E.indicator (1 : ℝ × ℝ → ℝ) (O z) ∂μ) = (μ.map O).real E := by
  have hm : Measurable (E.indicator (1 : ℝ × ℝ → ℝ)) := measurable_const.indicator hE
  rw [← integral_map hO.aemeasurable hm.aestronglyMeasurable]
  exact integral_indicator_one hE

/-- The joint law of the two alignments at any deterministic orientation equals its
spherical-prior law. Almost sure simplicity allows arbitrary measurable tie breaking. -/
theorem spherical_fixed_oracle_overlaps_law (n p q : ℕ) (hn : 2 ≤ n) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (c : Bool) (θ : SphericalParameters p q) :
    (K[n,p,q,ρ] θ).map (fun d ↦ sphericalOracleSquaredOverlaps n p q ρ
      (sphericalAnalysisSample c d) θ) = J[n,p,q,ρ].map (fun z ↦
        sphericalOracleSquaredOverlaps n p q ρ (sphericalAnalysisSample c z.1) z.2) := by
  let O := fun z : SphericalSample n p q × SphericalParameters p q ↦
    sphericalOracleSquaredOverlaps n p q ρ (sphericalAnalysisSample c z.1) z.2
  have hO : Measurable O := measurable_analyzed_oracle_overlaps n p q ρ c
  have hθ : Measurable (fun d ↦ O (d,θ)) := hO.comp (measurable_id.prodMk measurable_const)
  have ha : |ρ| < 1 := by rwa [abs_of_pos hρ]
  have hpens (m : ℕ) : 0 < pen[m,n,ρ] := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlt := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 ha)
    unfold oracleRidgePenalty
    positivity
  ext E hE
  let F := fun z ↦ E.indicator (1 : ℝ × ℝ → ℝ) (O z)
  have hF : Measurable F := (measurable_const.indicator hE).comp hO
  have hb z : ‖F z‖ ≤ 1 := by
    by_cases h : O z ∈ E <;> simp [F, h]
  have he := spherical_fixed_risk_eq_joint n p q ρ ha F hF 1 hb (by
    intro a A B hA hB hu hv
    filter_upwards [sphericalSamplingKernel_ae_ridge_gap_pos n p q ρ ha hn a c
      (hpens p) (hpens q)] with d hd
    exact congrArg (E.indicator (1 : ℝ × ℝ → ℝ)) (sphericalOracleSquaredOverlaps_rotate
      ρ A B hA hB d c a (sphericalReferenceParameters p q) hu hv (hpens p) (hpens q) hd).symm) θ
  change (∫ d, E.indicator 1 (O (d,θ)) ∂K[n,p,q,ρ] θ) = ∫ z, E.indicator 1 (O z) ∂J[n,p,q,ρ] at he
  rw [overlap_test_set _ _ hθ hE, overlap_test_set _ _ hO hE] at he
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    congrArg ENNReal.ofReal he

/-- For Gaussian rows with any common mean, subtracting that mean or centering the sample
gives the same joint law of squared alignments as the corresponding spherical experiment. -/
theorem gaussian_rows_fixed_oracle_overlaps_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n p q : ℕ) (hn : 2 ≤ n) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (θ : SphericalParameters p q)
    (R : Fin n → Ω → EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1)))
    (μ : EuclideanSpace ℝ (Fin (p+1) ⊕ Fin (q+1))) (hi : iIndepFun R P)
    (hl : ∀ i, HasLaw (R i) (multivariateGaussian μ (SphericalDesign.covariance ρ
      θ.1.val.ofLp θ.2.val.ofLp)) P) (c : Bool) :
    P.map (fun ω ↦ sphericalOracleSquaredOverlaps n p q ρ
      (fun i ↦ toLp 2 (ccaAnalysisRows R μ c ω i)) θ) =
      J[n,p,q,ρ].map (fun z ↦ sphericalOracleSquaredOverlaps n p q ρ
        (sphericalAnalysisSample c z.1) z.2) := by
  let F := fun d : SphericalSample n p q ↦ sphericalOracleSquaredOverlaps n p q ρ d θ
  have hF : Measurable F := (measurable_sphericalOracleSquaredOverlaps n p q ρ).comp
    (measurable_id.prodMk measurable_const)
  have h := gaussian_rows_spherical_analysis_hasLaw P n p q (by omega) ρ θ R μ hi hl c
  calc
    _ = ((K[n,p,q,ρ] θ).map (sphericalAnalysisSample c)).map F :=
      ((hasLaw_map hF.aemeasurable).fun_comp h).map_eq
    _ = _ := by
      rw [Measure.map_map hF (measurable_sphericalAnalysisSample n p q c)]
      exact spherical_fixed_oracle_overlaps_law n p q hn hρ hρ₁ c θ

/-- Above threshold, the squared distance of the pair of alignments to the interior
solution tends to zero in expectation for every deterministic sequence of directions. -/
theorem spherical_fixed_oracle_overlaps_mean_square
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k X Y : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (hX : X ∈ Ioo (0 : ℝ) 1) (hY : Y ∈ Ioo (0 : ℝ) 1)
    (he : oracleOverlapEquations g k (ρ^2) X Y)
    (θ : ∀ n, SphericalParameters (p n) (q n)) (c : Bool) :
    Tendsto (fun n ↦ ∫ d, dist (sphericalOracleSquaredOverlaps n (p n) (q n) ρ
      (sphericalAnalysisSample c d) (θ n)) (X,Y)^2 ∂K[n,p n,q n,ρ] (θ n)) atTop (𝓝 0) := by
  apply (spherical_prior_true_oracle_overlaps_mean_square hFSW p q hρ hρ₁ hg hk hp hq
    hX hY he c).congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  let O := fun z : SphericalSample n (p n) (q n) × SphericalParameters (p n) (q n) ↦
    sphericalOracleSquaredOverlaps n (p n) (q n) ρ (sphericalAnalysisSample c z.1) z.2
  have hO : Measurable O := measurable_analyzed_oracle_overlaps n (p n) (q n) ρ c
  have hθ : Measurable (fun d ↦ O (d,θ n)) := hO.comp (measurable_id.prodMk measurable_const)
  have hm : Measurable (fun a : ℝ × ℝ ↦ dist a (X,Y)^2) :=
    (measurable_id.dist measurable_const).pow_const 2
  change (∫ z, dist (O z) (X,Y)^2 ∂J[n,p n,q n,ρ]) =
    ∫ d, dist (O (d,θ n)) (X,Y)^2 ∂K[n,p n,q n,ρ] (θ n)
  rw [← integral_map hO.aemeasurable hm.aestronglyMeasurable,
    ← integral_map hθ.aemeasurable hm.aestronglyMeasurable]
  exact congrArg (fun ν : Measure (ℝ × ℝ) ↦ ∫ a, dist a (X,Y)^2 ∂ν)
    (spherical_fixed_oracle_overlaps_law n (p n) (q n) hn hρ hρ₁ c (θ n)).symm

/-- The two squared directional alignments converge separately in mean square.
One pair of overlap parameters works for every orientation sequence and both centerings. -/
theorem spherical_fixed_supercritical_oracle_alignments_mean_square
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (ht : g*k < (ρ^2)^2) :
    ∃ X ∈ Ioo (0 : ℝ) 1, ∃ Y ∈ Ioo (0 : ℝ) 1, oracleOverlapEquations g k (ρ^2) X Y ∧
      ∀ (θ : ∀ n, SphericalParameters (p n) (q n)) (c : Bool),
        let O := fun n (d : SphericalSample n (p n) (q n)) ↦
          sphericalOracleSquaredOverlaps n (p n) (q n) ρ (sphericalAnalysisSample c d) (θ n)
        Tendsto (fun n ↦ ∫ d, ((O n d).1-X)^2 ∂K[n,p n,q n,ρ] (θ n)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫ d, ((O n d).2-Y)^2 ∂K[n,p n,q n,ρ] (θ n)) atTop (𝓝 0) := by
  have ha : |ρ| < 1 := by rwa [abs_of_pos hρ]
  obtain ⟨X,hX,Y,hY,he⟩ := (interior_overlaps_iff_above_threshold hg hk
    (sq_pos_of_pos hρ) ((sq_lt_one_iff_abs_lt_one ρ).2 ha)).2 ht
  refine ⟨X,hX,Y,hY,he,?_⟩
  intro θ c O
  let P := fun n ↦ K[n,p n,q n,ρ] (θ n)
  have hlim := spherical_fixed_oracle_overlaps_mean_square hFSW p q hρ hρ₁ hg hk hp hq
    hX hY he θ c
  have hO (n : ℕ) : Measurable (O n) := (measurable_analyzed_oracle_overlaps n (p n) (q n) ρ c).comp
    (measurable_id.prodMk measurable_const)
  have hI (n : ℕ) : Integrable (fun d ↦ dist (O n d) (X,Y)^2) (P n) := by
    apply Integrable.of_bound (((hO n).dist measurable_const).pow_const 2).aestronglyMeasurable 1
    refine .of_forall fun d ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hd := overlapPair_dist_le_one (t := (X,Y)) (sphericalOracleSquaredOverlaps_mem_unit
      n (p n) (q n) ρ (sphericalAnalysisSample c d) (θ n))
      ⟨⟨hX.1.le,hX.2.le⟩,⟨hY.1.le,hY.2.le⟩⟩
    simpa only [one_pow] using pow_le_pow_left₀ dist_nonneg hd 2
  have proj (f : ℝ × ℝ → ℝ) (hf : ∀ a, |f a - f (X,Y)| ≤ dist a (X,Y)) :
      Tendsto (fun n ↦ ∫ d, (f (O n d)-f (X,Y))^2 ∂P n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ integral_nonneg fun d ↦ sq_nonneg _) (fun n ↦ ?_) hlim
    apply integral_mono_of_nonneg (.of_forall fun d ↦ sq_nonneg _) (hI n)
    exact .of_forall fun d ↦ (sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) (hf (O n d)) 2)
  constructor
  · exact proj Prod.fst fun a ↦ by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact le_max_left _ _
  · exact proj Prod.snd fun a ↦ by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact le_max_right _ _

end Papers.arxiv_2612_50207
