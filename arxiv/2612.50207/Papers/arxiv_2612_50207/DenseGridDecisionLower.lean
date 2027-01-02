/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianDenseGridTuning
public import Papers.arxiv_2612_50207.DenseGridDecisionRule
public import Papers.arxiv_2612_50207.DenseGridDecisionRisk
public import Papers.arxiv_2612_50207.DenseGridOracleUpper
public import Papers.arxiv_2612_50207.OracleMinimaxLimit
public import Papers.arxiv_2612_50207.OracleDecisionBounds
import Mathlib.Tactic

/-! # Fixed-orientation expected utility of a tuned ridge rule -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

local notation "D[" n "," p "," q "]" => SphericalSample n (p n) (q n)
local notation "Θ[" n "," p "," q "]" => SphericalParameters (p n) (q n)

/-- The moving bulk estimates of Theorem 7.1 in each fixed-orientation sampling
experiment. The frames align the signal coordinates before the bulk is extracted. -/
def SphericalGridBulkEstimates (p q : ℕ → ℕ) (ρ : ℝ) (hp₁ : ∀ n, 0 < p n)
    (g k : ℝ) (K : Set (ℝ × ℝ)) : Prop :=
  ∀ θ : ∀ n, Θ[n,p,q],
    ∃ (A : ∀ n, Matrix (Fin (p n+1)) (Fin (p n+1)) ℝ)
      (B : ∀ n, Matrix (Fin (q n+1)) (Fin (q n+1)) ℝ),
    (∀ n, (A n)ᵀ * A n = 1) ∧ (∀ n, (B n)ᵀ * B n = 1) ∧
    (∀ n, (A n)ᵀ *ᵥ (θ n).1.val = Pi.single 0 1) ∧
    (∀ n, (B n)ᵀ *ᵥ (θ n).2.val = Pi.single 0 1) ∧
    HasMovingBulkTraceEstimatesOn (fun n ↦ sphericalSamplingKernel n (p n) (q n) ρ (θ n))
      (fun c n ↦ ccaAnalysisRows (reducedBulkXRow
        (fun i (d : D[n,p,q]) ↦ d i) 0 (A n) (B n)) 0 c)
      (fun c n ↦ ccaAnalysisRows (reducedBulkYRow
        (fun i (d : D[n,p,q]) ↦ d i) 0 (A n) (B n)) 0 c) hp₁ g k K

/-- The selected penalties maximize the reported score up to an error tending to
zero in probability for each deterministic sequence of population directions. -/
def SphericalGridOptimization (p q : ℕ → ℕ) (ρ : ℝ) (η : ℕ → ℝ)
    (grid : ℕ → List (ℝ × ℝ)) (chosen : ∀ n, Bool → D[n,p,q] → ℝ × ℝ) : Prop :=
  ∀ θ : ∀ n, Θ[n,p,q],
    let P := fun n ↦ sphericalSamplingKernel n (p n) (q n) ρ (θ n)
    ∃ slack : ∀ n, D[n,p,q] → ℝ, TendsToZeroInProbability P slack ∧
      ∀ n, ∀ᵐ raw ∂P n, ∀ c z, z ∈ grid n →
        let d := sphericalAnalysisSample c raw
        let report := gridReportedScore n (p n) (q n) (bulkRowCount c n) (η n) d
        report z ≤ report (chosen n c d) + slack n raw

/-- A selected fresh-score limit gives an expected utility lower bound at a fixed
orientation. The bound also covers completion of a zero coefficient block. -/
theorem sphericalGrid_selected_utility_lower_of_score_limits
    (p q : ℕ → ℕ) {ρ U : ℝ} (hρ : 0 < ρ) (η : ℕ → ℝ)
    {K : Set (ℝ × ℝ)} (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    (grid : ℕ → List (ℝ × ℝ)) (hGK : ∀ n z, z ∈ grid n → z ∈ K)
    (chosen : ∀ n, Bool → D[n,p,q] → ℝ × ℝ) (hmem : ∀ n c d, chosen n c d ∈ grid n)
    (hmeas : ∀ n c, Measurable (chosen n c))
    (θ : ∀ n, Θ[n,p,q]) (c : Bool) (b : ℝ) (hb : b < U) :
    let P := fun n ↦ sphericalSamplingKernel n (p n) (q n) ρ (θ n)
    let data := fun n c (d : D[n,p,q]) ↦ sphericalAnalysisSample c d
    let chosenRaw := fun n c d ↦ chosen n c (data n c d)
    let dim := fun n ↦ (show 2 ≤ Fintype.card (Fin (p n+1) ⊕ Fin (q n+1)) by simp; omega)
    let report := fun n c d ↦ gridReportedScore n (p n) (q n) (bulkRowCount c n) (η n)
      (data n c d) (chosenRaw n c d)
    let fresh := fun n (w : (Fin (p n+1) ⊕ Fin (q n+1)) → ℝ) ↦ scoreCorrSq 1
      (ρ • vecMulVec (θ n).1.val.ofLp (θ n).2.val.ofLp) 1 (w ∘ Sum.inl) (w ∘ Sum.inr)
    let fit := fun n c d w ↦ IsNormalizedLeadingRidgeDirection
      (empiricalGram (fun i ↦ (data n c d i).ofLp)) (dim n) (chosenRaw n c d) w
    SelectedGridScoreLimits P report fresh fit (ρ^2*U) →
    ∀ᶠ n in atTop, b ≤ sphericalFixedRuleUtility n (p n) (q n) ρ c
      (fun d ↦ gridRidgeAction n (p n) (q n) (chosen n c d) d) (θ n) := by
  intro P data chosenRaw dim report fresh fit hr
  let direction n (d : D[n,p,q]) := gridRidgeDirection n (p n) (q n) (chosenRaw n c d)
    (sphericalAnalysisSample c d)
  let utility n (d : D[n,p,q]) := sphericalAlignmentUtility
    (gridRidgeAction n (p n) (q n) (chosenRaw n c d) (sphericalAnalysisSample c d)) (θ n)
  let score n (d : D[n,p,q]) := scoreCorrSq 1
    (ρ • vecMulVec (θ n).1.val.ofLp (θ n).2.val.ofLp) 1
    (direction n d ∘ Sum.inl) (direction n d ∘ Sum.inr)
  unfold SelectedGridScoreLimits at hr
  have hscore : TendsToZeroInProbability P (fun n d ↦ score n d - ρ^2*U) := by
    apply (hr.2 c direction ?_).2.1
    intro n
    apply Eventually.of_forall
    intro d
    have hz := hpos _ (hGK n _ (hmem n c (sphericalAnalysisSample c d)))
    exact selectedRidgeDirection_isNormalizedLeading _ (empiricalGram_posSemidef _) _ hz.1 hz.2
  apply expected_utility_lower_of_score_limit P score utility _ _ hρ hscore _ b hb
  · intro n
    exact measurable_alignment ((measurable_gridRidgeAction_of_mem n (p n) (q n) (grid n)
      (chosen n c) (hmeas n c) (hmem n c)).comp (measurable_sphericalAnalysisSample n (p n) (q n) c))
      measurable_const
  · exact fun _ _ ↦ alignment_bounds _ _
  · exact fun n ↦ .of_forall fun d ↦ gridRidge_score_le_utility n (p n) (q n) ρ (chosenRaw n c d)
      (sphericalAnalysisSample c d) (θ n)

/-- A tuned fit attains at least the oracle utility asymptotically along every sequence
of population orientations, under either centering convention. Completing a zero block
to a unit action can only increase the utility used for this lower bound. -/
theorem sphericalGrid_selected_utility_lower
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k U : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n : ℕ ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n : ℕ ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k)) (hp₁ : ∀ n, 0 < p n)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {η : ℕ → ℝ} (hposη : ∀ᶠ n in atTop, 0 < η n) (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / Real.log n) atTop atTop)
    (hint : (oracleRidgePenalty g ρ, oracleRidgePenalty k ρ) ∈ interior K)
    (grid : ℕ → List (ℝ × ℝ)) (hne : ∀ n, grid n ≠ [])
    (hGK : ∀ n z, z ∈ grid n → z ∈ K)
    (hmesh : Tendsto (fun n ↦ ⨆ z : K, Metric.infDist z.val
      (↑((grid n).toFinset) : Set (ℝ × ℝ))) atTop (𝓝 0))
    (hbulk : SphericalGridBulkEstimates p q ρ hp₁ g k K)
    (hdecision : SphericalOracleDecisionLimits p q ρ false U)
    (chosen : ∀ n, Bool → D[n,p,q] → ℝ × ℝ) (hmem : ∀ n c d, chosen n c d ∈ grid n)
    (hmeas : ∀ n c, Measurable (chosen n c))
    (hopt : SphericalGridOptimization p q ρ η grid chosen)
    (θ : ∀ n, Θ[n,p,q]) (c : Bool) (b : ℝ) (hb : b < U) :
    ∀ᶠ n in atTop, b ≤ sphericalFixedRuleUtility n (p n) (q n) ρ c
      (fun d ↦ gridRidgeAction n (p n) (q n) (chosen n c d) d) (θ n) := by
  let P n := sphericalSamplingKernel n (p n) (q n) ρ (θ n)
  let chosenRaw n c (d : D[n,p,q]) := chosen n c (sphericalAnalysisSample c d)
  obtain ⟨A,B,hA,hB,ha,hb' ,htrace⟩ := hbulk θ
  obtain ⟨X,Y,_,hbench,_,hselected⟩ := gaussian_denseGrid_oracle_tuning hFSW P
    (fun _ i d ↦ d i) (fun _ ↦ 0) (fun n ↦ (θ n).1.val) (fun n ↦ (θ n).2.val)
    (fun n ↦ mem_sphere_zero_iff_norm.mp (θ n).1.property)
    (fun n ↦ mem_sphere_zero_iff_norm.mp (θ n).2.property) hρ hρ₁
    (fun n ↦ (sphericalSamplingKernel_rows n (p n) (q n) ρ (θ n)).1)
    (fun n ↦ (sphericalSamplingKernel_rows n (p n) (q n) ρ (θ n)).2)
    hg hk hp hq hp₁ hK hpos hposη hzero hquartic A B hA hB ha hb' hint grid hne hGK hmesh htrace
  have hU : X*Y = U := tendsto_nhds_unique (hbench false).1 hdecision.1
  obtain ⟨slack,hs,hop⟩ := hopt θ
  have hr := hselected chosenRaw slack (fun n c' d ↦ hmem n c' _) hs hop
  apply sphericalGrid_selected_utility_lower_of_score_limits p q hρ η hpos grid hGK
    chosen hmem hmeas θ c b hb
  rw [← hU, ← mul_assoc]
  exact hr

end Papers.arxiv_2612_50207.SphericalDesign
