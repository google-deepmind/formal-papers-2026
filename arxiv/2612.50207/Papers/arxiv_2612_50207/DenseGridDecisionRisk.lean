/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleMinimaxLimit
public import Papers.arxiv_2612_50207.TrueOverlapDisintegration
public import Papers.arxiv_2612_50207.OracleDecisionBounds
import Mathlib.Tactic

/-! # Decision limits for a tuned rule under the sphere prior -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory ProbabilityTheory Set SphericalDesign
open scoped Topology

private theorem utility_bounds_of_uniform_lower (n p q : ℕ) (ρ : ℝ) (c : Bool)
    (a : SphericalSample n p q → SphericalParameters p q) (ha : Measurable a)
    {b : ℝ} (hb : ∀ θ, b ≤ sphericalFixedRuleUtility n p q ρ c a θ) :
    b ≤ sphericalRuleUtility n p q ρ c a ∧
      sphericalWorstLoss n p q ρ c (SphericalRandomizedRule.ofDeterministic a ha) ≤ 1-b := by
  let F := sphericalFixedRuleUtility n p q ρ c a
  let π₀ := sphericalDirectionPrior p q
  let R := SphericalRandomizedRule.ofDeterministic a ha
  have hF : Measurable F := by
    let f := fun z : SphericalParameters p q × SphericalSample n p q ↦
      sphericalAlignmentUtility (a (sphericalAnalysisSample c z.2)) z.1
    have hf : Measurable f := measurable_alignment
      (ha.comp ((measurable_sphericalAnalysisSample n p q c).comp measurable_snd)) measurable_fst
    exact (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := sphericalSamplingKernel n p q ρ)).measurable
  have hi : Integrable F π₀ := Integrable.of_bound hF.aestronglyMeasurable 1 (.of_forall fun θ ↦ by
    have h := randomized_fixed_bounds n p q ρ c R θ
    rw [pure_fixed] at h
    exact (Real.norm_of_nonneg h.1).trans_le h.2)
  constructor
  · rw [← pure_bayes n p q ρ c a ha, sphericalRandomizedRuleUtility_eq_average]
    change b ≤ ∫ θ, sphericalFixedRandomizedUtility n p q ρ c R θ ∂π₀
    have h θ : sphericalFixedRandomizedUtility n p q ρ c R θ = F θ :=
      pure_fixed n p q ρ c a ha θ
    simp_rw [h]
    simpa [π₀] using integral_mono (μ := π₀) (f := fun _ ↦ b) (integrable_const b) hi hb
  · apply ciSup_le
    intro θ
    rw [pure_fixed]
    exact sub_le_sub_left (hb θ) _

/-- If a rule asymptotically attains the oracle utility along every sequence of fixed
orientations, its prior utility and worst loss attain the two decision benchmarks. -/
theorem denseGrid_decision_limits_of_utility_lower (p q : ℕ → ℕ) {ρ U : ℝ} (c : Bool)
    (a : ∀ n, SphericalSample n (p n) (q n) → SphericalParameters (p n) (q n))
    (ha : ∀ n, Measurable (a n)) (hD : SphericalOracleDecisionLimits p q ρ c U)
    (hseq : ∀ (θ : ∀ n, SphericalParameters (p n) (q n)) (b : ℝ), b < U →
      ∀ᶠ n in atTop, b ≤ sphericalFixedRuleUtility n (p n) (q n) ρ c (a n) (θ n)) :
    Tendsto (fun n ↦ sphericalRuleUtility n (p n) (q n) ρ c (a n)) atTop (𝓝 U) ∧
    Tendsto (fun n ↦ sphericalWorstLoss n (p n) (q n) ρ c
      (SphericalRandomizedRule.ofDeterministic (a n) (ha n))) atTop (𝓝 (1-U)) := by
  classical
  let F n := sphericalFixedRuleUtility n (p n) (q n) ρ c (a n)
  let R n := SphericalRandomizedRule.ofDeterministic (a n) (ha n)
  -- A failure of the uniform lower bound would give a sequence of adverse orientations.
  have uniform (b : ℝ) (hb : b < U) : ∀ᶠ n in atTop, ∀ θ, b ≤ F n θ := by
    let θ n : SphericalParameters (p n) (q n) :=
      if h : ∃ θ, F n θ < b then h.choose else Classical.arbitrary _
    filter_upwards [hseq θ b hb] with n hn θ'
    by_contra! h
    have ex : ∃ θ, F n θ < b := ⟨θ',h⟩
    exact hn.not_gt (by simpa only [θ,dite_eq_left ex] using ex.choose_spec)
  have bounds (b : ℝ) (hb : b < U) := (uniform b hb).mono fun n hn ↦
    utility_bounds_of_uniform_lower n (p n) (q n) ρ c (a n) (ha n) hn
  constructor <;> apply tendsto_order.2 <;> constructor
  · intro b hb
    obtain ⟨t,hbt,ht⟩ := exists_between hb
    exact (bounds t ht).mono fun _ h ↦ hbt.trans_le h.1
  · intro b hb
    filter_upwards [hD.1.eventually_lt_const hb] with n hn
    rw [sphericalRandomizedBayesValue_eq_decisionValue] at hn
    exact (sphericalRuleUtility_le_decisionValue n (p n) (q n) ρ c (a n) (ha n)).trans_lt hn
  · intro b hb
    filter_upwards [hD.2.1.eventually_const_lt hb] with n hn
    have lower : BddBelow (range (sphericalWorstLoss n (p n) (q n) ρ c)) :=
      ⟨_,by rintro _ ⟨r,rfl⟩; exact worst_lower n (p n) (q n) ρ c r⟩
    exact hn.trans_le (ciInf_le lower (R n))
  · intro b hb
    obtain ⟨t,ht,hb'⟩ := exists_between hb
    filter_upwards [bounds (1-t) (by linarith)] with n hn
    linarith only [hn.2,hb']

/-- A squared score dominated by `ρ²` times bounded utility gives a lower bound on
expected utility. Only the utility needs to be measurable. -/
theorem expected_utility_lower_of_score_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (f v : ∀ n, Ω n → ℝ) (hvm : ∀ n, Measurable (v n)) (hv : ∀ n ω, v n ω ∈ Icc 0 1)
    {ρ U : ℝ} (hρ : 0 < ρ)
    (hf : TendsToZeroInProbability P (fun n ω ↦ f n ω - ρ^2*U))
    (hle : ∀ n, ∀ᵐ ω ∂P n, f n ω ≤ ρ^2*v n ω) (b : ℝ) (hb : b < U) :
    ∀ᶠ n in atTop, b ≤ ∫ ω, v n ω ∂P n := by
  let C := 1 + |U|
  have hC : 0 < C := by dsimp [C]; positivity
  have hρ₂ : 0 < ρ^2 := sq_pos_of_pos hρ
  let D n (ω : Ω n) := max 0 (U-v n ω) / C
  have hm n : Measurable (D n) := (measurable_const.max (measurable_const.sub (hvm n))).div_const _
  have hD n ω : D n ω ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (le_max_left ..) hC.le, (div_le_iff₀ hC).mpr ?_⟩
    rw [one_mul]
    exact max_le hC.le ((sub_le_self _ (hv n ω).1).trans
      ((le_abs_self U).trans (by dsimp [C]; linarith)))
  have hp : TendsToZeroInProbability P D := by
    intro ε he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hf (ρ^2*(ε*C)) (mul_pos hρ₂ (mul_pos he hC))) (fun _ ↦ zero_le) ?_
    intro n
    apply measure_mono_ae
    filter_upwards [hle n] with ω hω
    intro hd
    change ε ≤ |D n ω| at hd
    rw [abs_of_nonneg (hD n ω).1] at hd
    have hh := (le_div_iff₀ hC).mp hd
    rcases le_max_iff.mp hh with h | h
    · exact ((mul_pos he hC).not_ge h).elim
    change ρ^2*(ε*C) ≤ |f n ω - ρ^2*U|
    have hs := mul_le_mul_of_nonneg_left h hρ₂.le
    rw [mul_sub] at hs
    rw [abs_sub_comm]
    exact (hs.trans (sub_le_sub_left hω _)).trans (le_abs_self _)
  have hmean := trueOverlap_mean_of_bounded_tendsToZero P D hm hD hp
  filter_upwards [hmean.eventually_lt_const (div_pos (sub_pos.mpr hb) hC)] with n hn
  have int {v : Ω n → ℝ} (hm : Measurable v) (hb : ∀ ω, v ω ∈ Icc 0 1) :
      Integrable v (P n) := Integrable.of_bound hm.aestronglyMeasurable 1
    (.of_forall fun ω ↦ (Real.norm_of_nonneg (hb ω).1).trans_le (hb ω).2)
  have hav := integral_mono (μ := P n) (f := fun _ ↦ U) (integrable_const _)
    ((int (hvm n) (hv n)).add ((int (hm n) (hD n)).const_mul C)) (fun ω ↦ by
      change U ≤ v n ω + C*(max 0 (U-v n ω)/C)
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hC.ne']
      linarith only [le_max_right 0 (U-v n ω)])
  change (∫ _, U ∂P n) ≤ ∫ ω, v n ω + C*D n ω ∂P n at hav
  rw [integral_add (int (hvm n) (hv n)) ((int (hm n) (hD n)).const_mul _), integral_const_mul] at hav
  simp only [integral_const, probReal_univ, one_smul] at hav
  have hsmall := (lt_div_iff₀ hC).mp hn
  linarith only [hav,hsmall,mul_comm (∫ ω, D n ω ∂P n) C]

end Papers.arxiv_2612_50207
