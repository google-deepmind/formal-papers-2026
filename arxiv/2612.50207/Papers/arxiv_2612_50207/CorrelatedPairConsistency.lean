/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CorrelatedPairSeparation
public import Papers.arxiv_2612_50207.CenteredCompactConsistency
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Consistent estimation and tuning on the correlated-pair penalty path

The data matrix is formed after subtracting known means or after sample centering.
The Gram divisor is n in both cases. The corresponding trace divisors are n and n−1.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp Filter Set MeasureTheory ProbabilityTheory
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

/-- A positive even dimension in each view gives at least two pencil roots. -/
theorem correlatedPair_pencil_dimension (k l : ℕ) :
    2 ≤ Fintype.card (CorrelatedPairIndex k ⊕ CorrelatedPairIndex l) := by simp; omega

variable {k l : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "d(" j "," n ")" => ((j n+1)+(j n+1) : ℕ)
local notation "J" n => CorrelatedPairIndex (k n) ⊕ CorrelatedPairIndex (l n)
local notation "S[" n "]" => correlatedPairCovariance (k n) (l n)
local notation "dim[" n "]" => correlatedPair_pencil_dimension (k n) (l n)
local notation "K" => correlatedPairPath

variable (hBao : BaoGaussianNullUpperEdge)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (CorrelatedPairIndex (k n) ⊕ CorrelatedPairIndex (l n)))
    (μ : ∀ n, EuclideanSpace ℝ (CorrelatedPairIndex (k n) ⊕ CorrelatedPairIndex (l n)))
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n)
      (correlatedPairCovariance (k n) (l n))) (P n))
    (hx : Tendsto (fun n ↦ (d(k,n) : ℝ)/n) atTop (𝓝 (1/10:ℝ)))
    (hy : Tendsto (fun n ↦ (d(l,n) : ℝ)/n) atTop (𝓝 (3/10:ℝ)))

local notation "Z[" n "," ω "," c "]" => ccaAnalysisRows (R n) (μ n) c ω
local notation "ν[" n "," c "]" => cond c (n-1) n
local notation "A[" n "," ω "," c "," z "]" => fittedScorePopulation S[n] dim[n]
  (Prod.fst z) (Prod.snd z) (fun i ↦ toLp 2 (Z[n,ω,c] i))
local notation "H[" n "," ω "," c "," z "]" => traceCovarianceWithDivisor ν[n,c] dim[n]
  (Prod.fst z) (Prod.snd z) Z[n,ω,c]
local notation "Q[" n "," ω "," c "," z "]" => traceCorrSqWithDivisor ν[n,c] dim[n]
  (Prod.fst z) (Prod.snd z) Z[n,ω,c]
local notation "Hη[" n "," ω "," c "," z "," η "]" => smoothedTraceCovarianceWithDivisor
  ν[n,c] dim[n] (Prod.fst z) (Prod.snd z) (η n) Z[n,ω,c]
local notation "Qη[" n "," ω "," c "," z "," η "]" => smoothedTraceCorrSqWithDivisor
  ν[n,c] dim[n] (Prod.fst z) (Prod.snd z) (η n) Z[n,ω,c]

include hx hy in
private theorem correlatedPair_total_dimension :
    ∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ 1*n := by
  filter_upwards [(hx.add hy).eventually_lt_const (show (1/10:ℝ)+3/10 < 1 by norm_num),
    eventually_gt_atTop (0:ℕ)] with n h hn
  change (d(k,n):ℝ)/n + (d(l,n):ℝ)/n < 1 at h
  rw [← add_div, div_lt_one (by exact_mod_cast hn : (0:ℝ) < n)] at h
  simpa only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one, one_mul] using h.le

include hBao hi hl hx hy

private theorem correlatedPair_pointwise_gap_event (c : Bool) :
    Tendsto (fun n ↦ (P n).real {ω | ∀ z ∈ K, 1/200 ≤ leadingRidgeGap dim[n] z.1 z.2
      (empiricalGram Z[n,ω,c])}) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (correlatedPair_uniform_separation hBao P R μ hi hl hx hy) tendsto_const_nhds _
    (fun _ ↦ measureReal_le_one)
  intro n
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω hω z hz
  apply (hω c).2.trans (ciInf_le ?_ (⟨z, hz⟩ : K))
  refine ⟨0, ?_⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨ha, hb⟩ := correlatedPairPath_properties.2.2 _ a.property
  obtain ⟨F, hF, _⟩ := selectedRidgeBasis_spec _ (empiricalGram_posSemidef Z[n,ω,c])
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/500) ha.1)
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/500) hb.1)
  exact sub_nonneg.mpr ((hF _).symm.trans_le ((F.decreasing (show
    (0 : Fin 2).castLE dim[n] ≤ (1 : Fin 2).castLE dim[n] from Nat.zero_le _)).trans_eq (hF _)))

/-- The four uniform consistency conclusions of Theorem 6.1 for the correlated-pair model,
on the full penalty path, for either centering convention and every bandwidth tending to zero. -/
theorem correlatedPair_uniform_consistency (c : Bool) (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0)) :
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K, ‖H[n,ω,c,z.val] - A[n,ω,c,z.val]‖) ∧
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K,
      |Q[n,ω,c,z.val] - covarianceCorrSq A[n,ω,c,z.val]|) ∧
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K, ‖Hη[n,ω,c,z.val,η] - A[n,ω,c,z.val]‖) ∧
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K,
      |Qη[n,ω,c,z.val,η] - covarianceCorrSq A[n,ω,c,z.val]|) := by
  obtain ⟨_, hK, hk⟩ := correlatedPairPath_properties
  have hS n := correlatedPairCovariance_posSemidef (k n) (l n)
  have hσ : 0 < Real.sqrt (38/5) := by positivity
  have hM n : ‖S[n]‖ ≤ (Real.sqrt (38/5))^2 := by
    rw [Real.sq_sqrt (by norm_num)]
    exact correlatedPairCovariance_norm_le (k n) (l n)
  have floor (j : ℕ) : (correlatedPairMarginal j - (1:ℝ) • 1).PosSemidef := by
    simpa only [one_smul] using Matrix.le_iff.mp (correlatedPairMarginal_bounds j).1
  have hD := correlatedPair_total_dimension hx hy
  have hgap := correlatedPair_pointwise_gap_event hBao P R μ hi hl hx hy c
  cases c with
  | false =>
    let R₀ := fun n i (ω : Ω n) ↦ R n i ω - μ n
    have hi₀ n : iIndepFun (R₀ n) (P n) :=
      (hi n).comp (fun _ x ↦ x - μ n) (fun _ ↦ by fun_prop)
    have hl₀ n i : HasLaw (R₀ n i) (multivariateGaussian 0 S[n]) (P n) :=
      (gaussian_shift_to_zero (μ n) S[n]).fun_comp_hasLaw (hl n i)
    exact gaussian_compact_separated_consistency P R₀ _ hS hi₀ hl₀ (fun n ↦ dim[n]) K hK hk
      (by norm_num) hσ hM (by norm_num) (by norm_num) hD hgap (by norm_num)
      (fun n ↦ floor (k n)) (fun n ↦ floor (l n)) η hη
  | true =>
    exact gaussian_centered_compact_separated_consistency P R μ _ hS hi hl (fun n ↦ dim[n]) K
      hK hk (by norm_num) hσ hM (by norm_num) (by norm_num) hD hgap η hη
      (by norm_num) (fun n ↦ floor (k n)) (fun n ↦ floor (l n))

/-- Corollary 6.2 on the correlated-pair path. With no bandwidth use the ordinary criterion.
Supplying a bandwidth tending to zero gives the smoothed criterion. In each case the
selected fit has consistent reported performance, and approximate maximizers have vanishing
regret relative to the full path. -/
theorem correlatedPair_tuning (c : Bool) (bw : Option {η : ℕ → ℝ // Tendsto η atTop (𝓝 0)})
    (chosen : ∀ n, Ω n → K) :
    let q := fun n (ω : Ω n) (z : K) ↦ covarianceCorrSq A[n,ω,c,z.val]
    let qhat := fun n (ω : Ω n) (z : K) ↦ match bw with
      | none => Q[n,ω,c,z.val]
      | some η => Qη[n,ω,c,z.val,η.val]
    TendsToZeroInProbability P (fun n ω ↦ qhat n ω (chosen n ω) - q n ω (chosen n ω)) ∧
      ∀ ε : (∀ n, Ω n → ℝ), TendsToZeroInProbability P ε →
        (∀ n, ∀ᵐ ω ∂P n, (⨆ z, qhat n ω z) - ε n ω ≤ qhat n ω (chosen n ω)) →
        (∀ n, ∀ᵐ ω ∂P n, 0 ≤ tuningRegret (q n ω) (chosen n ω) ∧
          tuningRegret (q n ω) (chosen n ω) ≤ 2 * uniformError (qhat n ω) (q n ω) + ε n ω) ∧
        TendsToZeroInProbability P (fun n ω ↦ tuningRegret (q n ω) (chosen n ω)) ∧
        TendsToZeroInProbability P (fun n ω ↦ 2 * uniformError (qhat n ω) (q n ω) + ε n ω) := by
  intro q qhat
  apply unitInterval_criterion_tuning P qhat q chosen
  · intro n ω z
    dsimp only [qhat]
    cases bw with
    | none => exact traceCorrSqWithDivisor_mem_Icc _ _ _ _ _
    | some η => exact smoothedTraceCorrSqWithDivisor_mem_Icc _ _ _ _ _ _
  · intro n ω z
    exact fittedScoreCorrSq_mem_Icc S[n] (correlatedPairCovariance_posSemidef _ _)
      dim[n] z.val.1 z.val.2 _
  · dsimp only [qhat, q]
    cases bw with
    | none => exact (correlatedPair_uniform_consistency hBao P R μ hi hl hx hy c
        (fun _ ↦ 0) tendsto_const_nhds).2.1
    | some η => exact (correlatedPair_uniform_consistency hBao P R μ hi hl hx hy c η.val η.property).2.2.2

end Papers.arxiv_2612_50207
