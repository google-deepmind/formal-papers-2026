/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FixedEdgeCutoffKernel
public import Papers.arxiv_2612_50207.RidgeMatrixTraceTest
public import Papers.arxiv_2612_50207.RandomLevelPerturbation
public import Papers.arxiv_2612_50207.SignalSchurNormLimit
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Tactic

/-! # The smoothed matrix trace away from the upper edge in Lemma C.3 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix MeasureTheory SphericalDesign
open scoped Topology BoundedContinuousFunction Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The part of the smoothed trace retained by the cutoff χ, with the sign of (sm-trace). -/
noncomputable def cutoffSmoothedRidgeTrace {p q : ℕ} (n : ℕ)
    (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (x y : ℝ) (χ : ℝ →ᵇ ℝ) (η t : ℝ) : Two :=
  -ridgeMatrixTraceTest n S x y (fun z ↦ χ z * smoothedInverseWeight η (t-z))

/-- The matrix-valued global weak law in Lemma C.3, tested at fixed bounded continuous
scalar functions. The empirical test sums all ordered roots with their matrix weights. -/
def HasRidgeMatrixWeakLimit {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n))
    (S : ∀ n, Ω n → Matrix (Fin (p n) ⊕ Fin (q n)) (Fin (p n) ⊕ Fin (q n)) ℝ)
    (x y : ℕ → ℝ) (μ : VectorMeasure ℝ Two) : Prop :=
  ∀ f : ℝ →ᵇ ℝ, TendsToZeroInProbability P (fun n ω ↦
    ‖ridgeMatrixTraceTest n (S n ω) (x n) (y n) f - (∫ᵛ z, f z ∂•μ)‖)

/-- Weak convergence of each of the four matrix entries suffices for the global
test-function hypothesis in operator norm. -/
theorem HasRidgeMatrixWeakLimit.of_entries {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {S : ∀ n, Ω n → Matrix (Fin (p n) ⊕ Fin (q n)) (Fin (p n) ⊕ Fin (q n)) ℝ}
    {x y : ℕ → ℝ} {μ : VectorMeasure ℝ Two}
    (h : ∀ (f : ℝ →ᵇ ℝ) (i j : Fin 2), TendsToZeroInProbability P (fun n ω ↦
      ridgeMatrixTraceTest n (S n ω) (x n) (y n) f i j - (∫ᵛ z, f z ∂•μ) i j)) :
    HasRidgeMatrixWeakLimit P S x y μ :=
  fun f ↦ signalSchurNormLimit_of_entries P _ _ (h f)

/-- At a fixed cutoff below e, replacing t₀ by a random level converging to t₀ preserves
the matrix limit in operator norm. This holds also at t₀=e. -/
theorem cutoffSmoothedRidgeTrace_tendsTo {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (S : ∀ n, Ω n → Matrix (Fin (p n) ⊕ Fin (q n)) (Fin (p n) ⊕ Fin (q n)) ℝ)
    (x y : ℕ → ℝ) (μ : VectorMeasure ℝ Two) [IsFiniteMeasure μ.variation]
    (hweak : HasRidgeMatrixWeakLimit P S x y μ)
    {M : ℝ} (hM : 0 ≤ M) (hdim : ∀ᶠ n : ℕ in atTop, ((p n+q n:ℕ):ℝ)/n ≤ M)
    (hS : ∀ᶠ n in atTop, ∀ ω, (S n ω).PosSemidef)
    (hpen : ∀ᶠ n in atTop, 0 < x n ∧ 0 < y n)
    {e τ t₀ : ℝ} (hτ : 0 < τ) (he : e ≤ t₀) (χ : ℝ →ᵇ ℝ)
    (hunit : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1) (hzero : ∀ z, e-τ ≤ z → χ z = 0)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (t : ∀ n, Ω n → ℝ)
    (ht : TendsToZeroInProbability P (fun n ω ↦ t n ω-t₀)) :
    μ.Integrable (fun z ↦ χ z * (t₀-z)⁻¹) ∧
      TendsToZeroInProbability P (fun n ω ↦
        ‖cutoffSmoothedRidgeTrace n (S n ω) (x n) (y n) χ (η n) (t n ω) -
          (-(∫ᵛ z, χ z * (t₀-z)⁻¹ ∂•μ))‖) := by
  let ψ := cutoffInverseTest χ t₀ hτ
  have hψ : ⇑ψ = fun z ↦ χ z * (t₀-z)⁻¹ := funext (cutoffInverseTest_apply χ hτ he hzero)
  constructor
  · rw [← hψ]
    exact ψ.integrable μ.variation
  let L : Two := ∫ᵛ z, χ z * (t₀-z)⁻¹ ∂•μ
  let A := fun n (ω : Ω n) ↦ ridgeMatrixTraceTest n (S n ω) (x n) (y n) ψ
  let w := fun n (ω : Ω n) z ↦ χ z * smoothedInverseWeight (η n) (t n ω-z)
  let B := fun n (ω : Ω n) ↦ ridgeMatrixTraceTest n (S n ω) (x n) (y n) (w n ω)
  have hfixed : TendsToZeroInProbability P (fun n ω ↦ ‖A n ω-L‖) := by
    have same : (∫ᵛ z, ψ z ∂•μ) = L := congrArg (fun f : ℝ → ℝ ↦ ∫ᵛ z, f z ∂•μ) hψ
    simpa only [A, same] using hweak ψ
  have hpos : TendsToZeroInProbability P (fun n ω ↦ ‖B n ω-L‖) := by
    apply randomLevelPerturbation_tendsToZero P (half_pos hτ) hM hη hfixed ht
    filter_upwards [hdim, hS, hpen] with n hn hSn hxy
    intro ω hnear
    let b := (η n)^2/(τ/2)^3 + |t n ω-t₀|/(τ/2)^2
    have hb : 0 ≤ b := by dsimp only [b]; positivity
    have hd := ridgeMatrixTraceTest_norm_sub_le n (S n ω) (x n) (y n)
      (hSn ω) hxy.1 hxy.2 (w n ω) ψ b
      (fun i ↦ abs_smoothed_sub_cutoffInverseTest_le χ hτ he hunit hzero hnear _)
    simp only [abs_of_nonneg (norm_nonneg _)]
    calc ‖B n ω - L‖ ≤ ‖B n ω - A n ω‖ + ‖A n ω-L‖ := by
           simpa only [dist_eq_norm] using dist_triangle (B n ω) (A n ω) L
         _ ≤ M*b + ‖A n ω-L‖ := add_le_add (hd.trans (mul_le_mul_of_nonneg_right hn hb)) le_rfl
         _ = _ := add_comm _ _
  change TendsToZeroInProbability P (fun n ω ↦ ‖-(B n ω) - (-L)‖)
  simpa only [neg_sub_neg, norm_sub_rev L] using hpos

end Papers.arxiv_2612_50207
