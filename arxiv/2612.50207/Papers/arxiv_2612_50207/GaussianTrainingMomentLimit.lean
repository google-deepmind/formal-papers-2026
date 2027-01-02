/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.TrainingMomentIdentity
public import Papers.arxiv_2612_50207.GaussianExplicitScoreVariances
public import Papers.arxiv_2612_50207.ContinuousScoreVariance
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

/-! # Uniform limit of the training score covariance -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped Topology Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Pen" => ℝ × ℝ

private noncomputable def trainingInputs (g k ρ : ℝ) (z : Pen) :=
  (z, fullRootLimit g k ρ z, explicitScoreVariance false g k ρ z, explicitScoreVariance true g k ρ z)

private noncomputable def trainingMoment (p : Pen × ℝ × ℝ × ℝ) : Two :=
  !![1/2-p.1.1*p.2.2.1,p.2.1/2; p.2.1/2,1/2-p.1.2*p.2.2.2]

/-- The two diagonal entries remove the ridge contributions from the block energies.
The training cross covariance is half the leading root. -/
noncomputable def limitingTrainingScoreCovariance (g k ρ : ℝ) (z : Pen) : Two :=
  !![1/2-z.1*explicitScoreVariance false g k ρ z, fullRootLimit g k ρ z/2;
     fullRootLimit g k ρ z/2, 1/2-z.2*explicitScoreVariance true g k ρ z]

private theorem trainingMoment_continuous : Continuous trainingMoment := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [trainingMoment] <;> fun_prop

private theorem trainingInputs_continuousAt {g k ρ : ℝ} {z : Pen}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) :
    ContinuousAt (trainingInputs g k ρ) z :=
  continuousAt_id.prodMk ((fullRootLimit_continuousAt hg hk hx hy).prodMk
    ((explicitScoreVariance_continuousAt false hg hk hx hy).prodMk
      (explicitScoreVariance_continuousAt true hg hk hx hy)))

/-- The limiting training covariance is continuous through the detection threshold. -/
theorem limitingTrainingScoreCovariance_continuousAt {g k ρ : ℝ} {z : Pen}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) :
    ContinuousAt (limitingTrainingScoreCovariance g k ρ) z := by
  change ContinuousAt (trainingMoment ∘ trainingInputs g k ρ) z
  exact trainingMoment_continuous.continuousAt.comp (trainingInputs_continuousAt hg hk hx hy)

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- Uniform in the penalties and both centering conventions, the training covariance
of every normalized leading direction converges to the displayed matrix. The second
conclusion specializes this to the selected fit used by the estimator. -/
theorem gaussian_trainingScoreCovariance_uniform_on_compact
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    {K : Set Pen} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2) :
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let Z := fun c n (ω : Ω n) ↦ ccaAnalysisRows (R n) (m n) c ω
    let S := fun c n (ω : Ω n) ↦ empiricalGram (Z c n ω)
    let M := fun c n (ω : Ω n) (w : (J n) → ℝ) ↦
      let H := S c n ω
      scoreCovariance H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let V := limitingTrainingScoreCovariance g k ρ
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w ∧ ε ≤ ‖M c n ω w-V z‖})
      atTop (𝓝 0)) ∧
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ε ≤ ‖trainingScoreCovariance (dim n) z.1 z.2 (Z c n ω) - V z‖}) atTop (𝓝 0)) := by
  intro dim Z S M V
  let s := fullRootLimit g k ρ
  let L := fun c n (ω : Ω n) (z : Pen) ↦
    selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE (dim n)) (S c n ω)
  let D := trainingInputs g k ρ
  let α := fun (n : ℕ) (w : (J n) → ℝ) ↦ ‖toLp 2 (w ∘ Sum.inl)‖^2
  let β := fun (n : ℕ) (w : (J n) → ℝ) ↦ ‖toLp 2 (w ∘ Sum.inr)‖^2
  let err := fun (n : ℕ) (z : Pen) (w : (J n) → ℝ) ↦ max
    |α n w-explicitScoreVariance false g k ρ z| |β n w-explicitScoreVariance true g k ρ z|
  have root := (gaussian_paired_full_root_uniform_on_compacts_of_fanSunWang
    hFSW P R m u v hu hv hρ hi hl hg hk hp hq hK hpos).1
  have var := (gaussian_paired_explicit_score_variances_uniform_of_fanSunWang
    hFSW P R m u v hu hv hρ hi hl hg hk hp hq hK hpos).1
  have sc : ContinuousOn s K := fun z hz ↦
    (fullRootLimit_continuousAt hg hk (hpos z hz).1 (hpos z hz).2).continuousWithinAt
  have spos (z) (hz : z ∈ K) : 0 < s z :=
    (scalar_dyson_solution hg hk (hpos z hz).1 (hpos z hz).2
      (performanceCoordinate_spec (ρ := ρ) hg hk (hpos z hz).1 (hpos z hz).2).1).1
  obtain ⟨b,hb,hfloor⟩ := hK.exists_forall_le' sc spos
  have dcont : ContinuousOn D K := fun z hz ↦
    (trainingInputs_continuousAt hg hk (hpos z hz).1 (hpos z hz).2).continuousWithinAt
  suffices allDirs : ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w ∧ ε ≤ ‖M c n ω w-V z‖})
      atTop (𝓝 0) by
    refine ⟨allDirs,fun ε hε ↦ ?_⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (allDirs ε hε)
      (fun _ ↦ zero_le) _
    intro n
    apply measure_mono
    rintro ω ⟨c,z,hz,he⟩
    let w := selectedRidgeDirection z.1 z.2 ((0:Fin 2).castLE (dim n)) (S c n ω)
    refine ⟨c,z,hz,w,selectedRidgeDirection_isNormalizedLeading _ (empiricalGram_posSemidef _) _
      (hpos z hz).1 (hpos z hz).2,?_⟩
    rw [trainingScoreCovariance_eq_scoreCovariance] at he
    exact he
  intro ε hε
  obtain ⟨δ,hδ,close⟩ := Metric.mem_uniformity_dist.mp
    ((hK.image_of_continuousOn dcont).uniformContinuousAt_of_continuousAt trainingMoment
      (fun _ _ ↦ trainingMoment_continuous.continuousAt) (Metric.dist_mem_uniformity hε))
  let r := min δ b
  have hr : 0 < r := lt_min hδ hb
  let badRoot := fun n ↦ {ω : Ω n | ∃ c z, z ∈ K ∧ r ≤ |L c n ω z - s z|}
  let badVar := fun n ↦ {ω : Ω n | ∃ c z, z ∈ K ∧ ∃ w,
    IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w ∧ δ ≤ err n z w}
  have hvar : Tendsto (fun n ↦ P n (badVar n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (var δ hδ) (fun _ ↦ zero_le) _
    intro n
    apply measure_mono
    rintro ω ⟨c,z,hz,w,hw,he⟩
    refine ⟨c,z,hz,w,hw,?_⟩
    obtain ⟨hxx,hyy⟩ := scoreCovariance_diagonal ρ (u n) (v n) w
    dsimp only
    rw [hxx,hyy]
    exact he
  have hroot : Tendsto (fun n ↦ P n (badRoot n)) atTop (𝓝 0) := root r hr
  have total := hroot.add hvar
  rw [add_zero] at total
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds total (fun _ ↦ zero_le) _
  intro n
  apply (measure_mono _).trans (measure_union_le (badRoot n) (badVar n))
  rintro ω ⟨c,z,hz,w,hw,herr⟩
  by_contra hn
  have hroot' : |L c n ω z - s z| < r := lt_of_not_ge (fun he ↦ hn (Or.inl ⟨c,z,hz,he⟩))
  have hvar' : err n z w < δ := lt_of_not_ge (fun he ↦ hn (Or.inr ⟨c,z,hz,w,hw,he⟩))
  have hs : 0 < L c n ω z := by
    have hh := (abs_lt.mp (hroot'.trans_le (min_le_right _ _))).1
    linarith only [hh,hfloor z hz]
  let x := (z, L c n ω z, α n w, β n w)
  have hx : dist x (D z) < δ := by
    change max (dist z z) (max (dist (L c n ω z) (s z)) (max
      (dist (α n w) (explicitScoreVariance false g k ρ z))
      (dist (β n w) (explicitScoreVariance true g k ρ z)))) < δ
    rw [dist_self,Real.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_lt hδ (max_lt (hroot'.trans_le (min_le_left _ _)) hvar')
  have hd : dist (trainingMoment (D z)) (trainingMoment x) < ε :=
    close ((dist_comm ..).trans_lt hx) (mem_image_of_mem D hz)
  rw [dist_comm,dist_eq_norm] at hd
  have eqn : M c n ω w = trainingMoment x :=
    hw.trainingScoreCovariance_eq (empiricalGram_posSemidef _).isHermitian hs
  rw [eqn] at herr
  exact herr.not_gt hd

end Papers.arxiv_2612_50207.SphericalDesign
