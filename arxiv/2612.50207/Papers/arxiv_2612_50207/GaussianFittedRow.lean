/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianRowRotation
public import Papers.arxiv_2612_50207.FittedRowTail
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic

/-! # Gaussian fitted-score maximum

The known-mean score bound in Appendix B.1 follows by applying the spherical
estimate to a single measurable direction chosen from the joint Gram matrix.
-/

@[expose] public section

namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped Topology

variable {n p q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "J" => Fin p ⊕ Fin q
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ J

/-- Conditioning an invariant design on a measurable Gram event of positive
probability preserves the bound for the same fit. -/
theorem fittedRowScore_max_tail_given_gram (P : Measure (J → E)) [IsProbabilityMeasure P]
    (hrot : ∀ O : E ≃ₗᵢ[ℝ] E, P.map (fun z j ↦ O (z j)) = P)
    (fit : Matrix J J ℝ → J → ℝ) (hf : Measurable fit) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : ∀ᵐ z ∂P, ridgeFitNormSq fit x y z = 1)
    (G : Set (Matrix J J ℝ)) (hG : MeasurableSet G)
    (hpos : P {z | empiricalGram (viewData z id) ∈ G} ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (ProbabilityTheory.cond P {z | empiricalGram (viewData z id) ∈ G}).real
      {z | ∃ i : Fin n, 2*t < √n * ‖fittedRowScore fit z i‖} ≤ 4*n*exp (-t^2/2) := by
  let A := {z : J → E | empiricalGram (viewData z id) ∈ G}
  have hA : MeasurableSet A := hG.preimage measurable_jointGram
  let Q := ProbabilityTheory.cond P A
  have : IsProbabilityMeasure Q := cond_isProbabilityMeasure hpos
  apply fittedRowScore_max_tail fit Q _ hf hx hy (cond_absolutelyContinuous.ae_le hw) ht
  intro O
  let T := fun (z : J → E) j ↦ O (z j)
  have hT : P.map T = P := hrot O
  have hm : Measurable T := by dsimp [T]; fun_prop
  have hp : T ⁻¹' A = A := by ext z; simp [A, T, empiricalGram_rotateRows]
  have hrestrict : (P.restrict A).map T = P.restrict A := by
    simpa only [hp, hT] using (Measure.restrict_map (μ := P) hm hA).symm
  change ((P A)⁻¹ • P.restrict A).map T = (P A)⁻¹ • P.restrict A
  rw [Measure.map_smul _ hm.aemeasurable, hrestrict]

/-- For independent Gaussian residual rows, the probability that any full-sample
score exceeds 2t/√n is at most 4n exp(−t²/2). The selection and the rows may depend
on each other through the full joint Gram matrix. -/
theorem gaussian_fittedRowScore_max_tail (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → F) (S : Matrix J J ℝ) (hi : iIndepFun R P)
    (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P)
    (fit : Matrix J J ℝ → J → ℝ) (hf : Measurable fit) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : ∀ᵐ ω ∂P, ridgeFitNormSq fit x y (observationColumns (fun i ↦ R i ω)) = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∃ i : Fin n, 2*t < √n * ‖fittedRowScore fit (observationColumns (fun k ↦ R k ω)) i‖}
      ≤ 4*n*exp (-t^2/2) := by
  let Z := fun ω ↦ observationColumns (fun k ↦ R k ω)
  have hZ : AEMeasurable Z P := by
    apply Measurable.comp_aemeasurable (g := observationColumns)
    · unfold observationColumns
      fun_prop
    · exact AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
  have hn : ∀ᵐ z ∂P.map Z, ridgeFitNormSq fit x y z = 1 :=
    (ae_map_iff hZ (measurableSet_eq_fun (measurable_ridgeFitNormSq fit hf x y) measurable_const)).2 hw
  have h := fittedRowScore_max_tail fit (P.map Z) (gaussian_columns_rotationInvariant P R S hi hlaw)
    hf hx hy hn ht
  rw [map_measureReal_apply_of_aemeasurable hZ (by
    simp only [ofPred_exists]
    apply MeasurableSet.iUnion; intro i; exact measurableSet_lt measurable_const
      (measurable_const.mul (measurable_fittedRowScore fit hf i).norm))] at h
  exact h

/-- The finite-sample rate for eq:score-bound: at 4√(log n / n) the probability is
at most 4/n. All dimensions, covariances and selectors may vary with n. -/
theorem gaussian_fittedRowScore_log_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → F) (S : Matrix J J ℝ) (hi : iIndepFun R P)
    (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P)
    (fit : Matrix J J ℝ → J → ℝ) (hf : Measurable fit) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : ∀ᵐ ω ∂P, ridgeFitNormSq fit x y (observationColumns (fun i ↦ R i ω)) = 1)
    (hn : 0 < n) :
    P.real {ω | ∃ i : Fin n, 4*√(log n / n) <
      ‖fittedRowScore fit (observationColumns (fun k ↦ R k ω)) i‖} ≤ 4/n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast hn)
  let t := 2*√(log n)
  have h := gaussian_fittedRowScore_max_tail P R S hi hlaw fit hf hx hy hw
    (show 0 ≤ t by dsimp [t]; positivity)
  have he : exp (-t^2/2) = ((n:ℝ)^2)⁻¹ := by
    rw [show -t^2/2 = -(2*log n) by dsimp [t]; nlinarith [Real.sq_sqrt hl],
      Real.exp_neg, show 2*log n = log n + log n by ring, Real.exp_add, Real.exp_log hn', sq]
  rw [he] at h
  refine (measureReal_mono (μ := P) ?_).trans (h.trans_eq (by field_simp))
  rintro ω ⟨i, hi'⟩
  refine ⟨i, ?_⟩
  rw [Real.sqrt_div hl, ← mul_div_assoc] at hi'
  have hh := (div_lt_iff₀ (Real.sqrt_pos.mpr hn')).mp hi'
  dsimp [t]
  linarith only [hh]

section Limit

variable {pDim qDim : ℕ → ℕ} {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
local notation "Idx" n => (Fin (pDim n) ⊕ Fin (qDim n))

/-- The probability of exceeding 4√(log n/n) tends to zero for a triangular array.
This implies the stochastic order stated in eq:score-bound. -/
theorem gaussian_fittedRowScore_max_tendsto_zero
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (fit : ∀ n, Matrix (Idx n) (Idx n) ℝ → (Idx n) → ℝ) (hf : ∀ n, Measurable (fit n))
    (x y : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (hy : ∀ n, 0 ≤ y n)
    (hw : ∀ n, ∀ᵐ ω ∂P n, ridgeFitNormSq (fit n) (x n) (y n)
      (observationColumns (fun i ↦ R n i ω)) = 1) :
    Filter.Tendsto (fun n ↦ (P n).real {ω | ∃ i : Fin n, 4*√(log n / n) <
      ‖fittedRowScore (fit n) (observationColumns (fun k ↦ R n k ω)) i‖})
      Filter.atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (4:ℝ))
  · exact Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
    exact gaussian_fittedRowScore_log_bound (P n) (R n) (S n) (hi n) (hlaw n)
      (fit n) (hf n) (hx n) (hy n) (hw n) hn

end Limit
end Papers.arxiv_2612_50207
