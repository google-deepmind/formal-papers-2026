/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.Population
public import Papers.arxiv_2612_50207.Tuning
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # Correlation of the fitted scores under the fresh observation law (Section 3) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory Matrix
open scoped Real

variable {T : Type*} [MeasurableSpace T] {p q : ℕ}

/-- Matrix of coordinate covariances under the test observation law. -/
noncomputable def scoreCovarianceBlock (ν : Measure T) (X : T → Fin p → ℝ)
    (Y : T → Fin q → ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun j k ↦ cov[fun z ↦ X z j, fun z ↦ Y z k; ν]

theorem memLp_linearScore {ν : Measure T} {X : T → Fin p → ℝ}
    (hX : ∀ j, MemLp (fun z ↦ X z j) 2 ν) (a : Fin p → ℝ) :
    MemLp (fun z ↦ a ⬝ᵥ X z) 2 ν :=
  memLp_finsetSum _ fun i _ ↦ (hX i).const_mul (a i)

/-- The covariance of two linear scores with arbitrary means. -/
theorem covariance_linearScores {ν : Measure T} [IsProbabilityMeasure ν]
    {X : T → Fin p → ℝ} {Y : T → Fin q → ℝ}
    (hX : ∀ j, MemLp (fun z ↦ X z j) 2 ν) (hY : ∀ j, MemLp (fun z ↦ Y z j) 2 ν)
    (a : Fin p → ℝ) (b : Fin q → ℝ) :
    cov[fun z ↦ a ⬝ᵥ X z, fun z ↦ b ⬝ᵥ Y z; ν] = a ⬝ᵥ (scoreCovarianceBlock ν X Y *ᵥ b) := by
  change cov[fun z ↦ ∑ i, a i * X z i, fun z ↦ ∑ j, b j * Y z j; ν] = _
  rw [covariance_fun_sum_fun_sum (fun i ↦ (hX i).const_mul (a i))
    (fun j ↦ (hY j).const_mul (b j))]
  simp only [covariance_const_mul_left, covariance_const_mul_right, scoreCovarianceBlock,
    dotProduct, mulVec, of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem variance_linearScore {ν : Measure T} [IsProbabilityMeasure ν] {X : T → Fin p → ℝ}
    (hX : ∀ j, MemLp (fun z ↦ X z j) 2 ν) (a : Fin p → ℝ) :
    Var[fun z ↦ a ⬝ᵥ X z; ν] = a ⬝ᵥ (scoreCovarianceBlock ν X X *ᵥ a) := by
  rw [← covariance_self (memLp_linearScore hX a).aemeasurable, covariance_linearScores hX hX]

/-- The squared population correlation in eq:target for fixed fitted directions. -/
theorem freshScoreCorrSq_eq_scoreCorrSq {ν : Measure T} [IsProbabilityMeasure ν]
    {X : T → Fin p → ℝ} {Y : T → Fin q → ℝ}
    (hX : ∀ j, MemLp (fun z ↦ X z j) 2 ν) (hY : ∀ j, MemLp (fun z ↦ Y z j) 2 ν)
    (a : Fin p → ℝ) (b : Fin q → ℝ) :
    cov[fun z ↦ a ⬝ᵥ X z, fun z ↦ b ⬝ᵥ Y z; ν]^2 /
        (Var[fun z ↦ a ⬝ᵥ X z; ν] * Var[fun z ↦ b ⬝ᵥ Y z; ν]) =
      scoreCorrSq (scoreCovarianceBlock ν X X) (scoreCovarianceBlock ν X Y)
        (scoreCovarianceBlock ν Y Y) a b := by
  rw [covariance_linearScores hX hY, variance_linearScore hX, variance_linearScore hY, scoreCorrSq]

/-- Given the training data, the regular conditional distribution of an independent fresh
observation is its marginal law. This identifies the same kernel for all fitted directions. -/
theorem condDistrib_independent_fresh {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [StandardBorelSpace T] [Nonempty T] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure T} [IsProbabilityMeasure ν] {d : Ω → D} {z : Ω → T}
    (hd : AEMeasurable d μ) (hz : AEMeasurable z μ) (hlaw : μ.map z = ν)
    (hind : IndepFun d z μ) :
    condDistrib z d μ =ᵐ[μ.map d] Kernel.const D ν := by
  apply condDistrib_ae_eq_of_measure_eq_compProd hd hz
  rw [Measure.compProd_const, ← hlaw, hind.map_prod_eq_prod_map_map hd hz]

/-- Eq:target under the conditional test law, almost surely in the training data. The
exceptional set is common to all directions, which may be selected from the data. -/
theorem conditionalFreshScoreCorrSq_eq_scoreCorrSq {Ω D : Type*}
    [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace T] [Nonempty T]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure T} [IsProbabilityMeasure ν]
    {d : Ω → D} {z : Ω → T} (hd : AEMeasurable d μ) (hz : AEMeasurable z μ)
    (hlaw : μ.map z = ν) (hind : IndepFun d z μ) {X : T → Fin p → ℝ} {Y : T → Fin q → ℝ}
    (hX : ∀ j, MemLp (fun s ↦ X s j) 2 ν) (hY : ∀ j, MemLp (fun s ↦ Y s j) 2 ν) :
    ∀ᵐ data ∂μ.map d, ∀ (a : Fin p → ℝ) (b : Fin q → ℝ),
      let κ := condDistrib z d μ data
      cov[fun s ↦ a ⬝ᵥ X s, fun s ↦ b ⬝ᵥ Y s; κ]^2 /
          (Var[fun s ↦ a ⬝ᵥ X s; κ] * Var[fun s ↦ b ⬝ᵥ Y s; κ]) =
        scoreCorrSq (scoreCovarianceBlock ν X X) (scoreCovarianceBlock ν X Y)
          (scoreCovarianceBlock ν Y Y) a b := by
  filter_upwards [condDistrib_independent_fresh hd hz hlaw hind] with data hdata
  intro a b
  dsimp only
  rw [hdata, Kernel.const_apply]
  exact freshScoreCorrSq_eq_scoreCorrSq hX hY a b

/-- Signed correlation of two scores, interpreted on their positive-variance domain. -/
noncomputable def signedFreshScoreCorrelation (ν : Measure T) (F H : T → ℝ) : ℝ :=
  cov[F, H; ν] / (√Var[F; ν] * √Var[H; ν])

theorem signedFreshScoreCorrelation_sq (ν : Measure T) (F H : T → ℝ) :
    signedFreshScoreCorrelation ν F H ^ 2 = cov[F, H; ν]^2 / (Var[F; ν] * Var[H; ν]) := by
  rw [signedFreshScoreCorrelation, div_pow, mul_pow, Real.sq_sqrt (variance_nonneg _ _),
    Real.sq_sqrt (variance_nonneg _ _)]

/-- In the spherical model the population signed correlation has maximum `ρ` attained
at the same unit pair `(u,v)`. The assertion needs only the specified second moments. -/
theorem spherical_signedFreshScoreCorrelation_max {ν : Measure T} [IsProbabilityMeasure ν]
    {X : T → Fin p → ℝ} {Y : T → Fin q → ℝ}
    (hX : ∀ j, MemLp (fun z ↦ X z j) 2 ν) (hY : ∀ j, MemLp (fun z ↦ Y z j) 2 ν)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (u : Fin p → ℝ) (v : Fin q → ℝ)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (hxx : scoreCovarianceBlock ν X X = 1) (hyy : scoreCovarianceBlock ν Y Y = 1)
    (hxy : scoreCovarianceBlock ν X Y = ρ • vecMulVec u v) :
    let r := fun a b ↦ signedFreshScoreCorrelation ν (fun z ↦ a ⬝ᵥ X z) (fun z ↦ b ⬝ᵥ Y z)
    r u v = ρ ∧ ∀ (a : Fin p → ℝ) (b : Fin q → ℝ),
      0 < Var[fun z ↦ a ⬝ᵥ X z; ν] → 0 < Var[fun z ↦ b ⬝ᵥ Y z; ν] → r a b ≤ ρ := by
  intro r
  constructor
  · simp [r, signedFreshScoreCorrelation, covariance_linearScores hX hY, variance_linearScore hX,
      variance_linearScore hY, hxx, hyy, hxy, smul_mulVec, vecMulVec_mulVec,
      dotProduct_smul, hu, hv]
  · intro a b ha hb
    rw [variance_linearScore hX, hxx, one_mulVec] at ha
    rw [variance_linearScore hY, hyy, one_mulVec] at hb
    have hs := (spherical_optimum u v hu hv ρ).2 a b ha hb
    have he : r a b ^ 2 = scoreCorrSq 1 (ρ • vecMulVec u v) 1 a b := by
      rw [show r a b = _ from rfl, signedFreshScoreCorrelation_sq,
        freshScoreCorrSq_eq_scoreCorrSq hX hY, hxx, hxy, hyy]
    nlinarith [sq_nonneg (r a b - ρ)]

/-- Positive changes of scale of the two individual scores preserve their signed correlation. -/
theorem signedFreshScoreCorrelation_pos_scale (ν : Measure T) (F H : T → ℝ)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    signedFreshScoreCorrelation ν (fun s ↦ c * F s) (fun s ↦ d * H s) =
      signedFreshScoreCorrelation ν F H := by
  simp only [signedFreshScoreCorrelation, covariance_const_mul_left, covariance_const_mul_right,
    variance_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le, Real.sqrt_sq hd.le]
  convert mul_div_mul_left (cov[F, H; ν]) (√Var[F; ν] * √Var[H; ν]) (mul_ne_zero hc.ne' hd.ne')
    using 1
  ring

/-- All nonzero block scalings, including sign changes, preserve the squared target. -/
theorem scoreCorrSq_block_scale (Sxx : Matrix (Fin p) (Fin p) ℝ)
    (Sxy : Matrix (Fin p) (Fin q) ℝ) (Syy : Matrix (Fin q) (Fin q) ℝ)
    (a : Fin p → ℝ) (b : Fin q → ℝ) {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    scoreCorrSq Sxx Sxy Syy (c • a) (d • b) = scoreCorrSq Sxx Sxy Syy a b := by
  simp only [scoreCorrSq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  convert mul_div_mul_left ((a ⬝ᵥ (Sxy *ᵥ b)) ^ 2)
    ((a ⬝ᵥ (Sxx *ᵥ a)) * (b ⬝ᵥ (Syy *ᵥ b))) (pow_ne_zero 2 (mul_ne_zero hc hd))
    using 1
  ring

/-- Any upper bound on the signed correlations of positive-variance pairs bounds the
squared target by its square. Apply the signed bound to both signs of the first direction. -/
theorem freshScoreCorrSq_mem_of_signed_bound {ν : Measure T} [IsProbabilityMeasure ν]
    {X : T → Fin p → ℝ} {Y : T → Fin q → ℝ}
    (hX : ∀ j, MemLp (fun z ↦ X z j) 2 ν) (hY : ∀ j, MemLp (fun z ↦ Y z j) 2 ν)
    (ρ : ℝ) (hmax : ∀ (a : Fin p → ℝ) (b : Fin q → ℝ),
      0 < Var[fun z ↦ a ⬝ᵥ X z; ν] → 0 < Var[fun z ↦ b ⬝ᵥ Y z; ν] →
        signedFreshScoreCorrelation ν (fun z ↦ a ⬝ᵥ X z) (fun z ↦ b ⬝ᵥ Y z) ≤ ρ)
    (a : Fin p → ℝ) (b : Fin q → ℝ)
    (ha : 0 < Var[fun z ↦ a ⬝ᵥ X z; ν]) (hb : 0 < Var[fun z ↦ b ⬝ᵥ Y z; ν]) :
    scoreCorrSq (scoreCovarianceBlock ν X X) (scoreCovarianceBlock ν X Y)
      (scoreCovarianceBlock ν Y Y) a b ∈ Set.Icc 0 (ρ^2) := by
  rw [← freshScoreCorrSq_eq_scoreCorrSq hX hY, ← signedFreshScoreCorrelation_sq]
  have h := hmax a b ha hb
  have h' := hmax (-a) b (by simpa only [neg_dotProduct, variance_fun_neg] using ha) hb
  simp only [neg_dotProduct, signedFreshScoreCorrelation, covariance_fun_neg_left,
    variance_fun_neg, neg_div] at h'
  exact ⟨sq_nonneg _, sq_le_sq' (neg_le.mp h') h⟩

/-- The total loss splits into two nonnegative parts for any selected search point.
The search set may be infinite and the best ridge value may be unattained. -/
theorem loss_eq_oracle_shortfall_add_tuningRegret {K : Type*} (Q : K → ℝ) (k : K)
    (ρ : ℝ) (h : ∀ j, Q j ≤ ρ^2) :
    ρ^2 - Q k = (ρ^2 - ⨆ j, Q j) + tuningRegret Q k ∧
      0 ≤ ρ^2 - ⨆ j, Q j ∧ 0 ≤ tuningRegret Q k := by
  let : Nonempty K := ⟨k⟩
  have hb : BddAbove (Set.range Q) := ⟨ρ^2, by rintro _ ⟨j, rfl⟩; exact h j⟩
  exact ⟨by unfold tuningRegret; ring, sub_nonneg.mpr (ciSup_le h), sub_nonneg.mpr (le_ciSup hb k)⟩

end Papers.arxiv_2612_50207
