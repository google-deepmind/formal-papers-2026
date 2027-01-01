/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.CombFactorCost
public import Papers.quantum_learning_and_measurement.CombFactorContour

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integral identity for a normalized purified response

The tester is represented by a positive semidefinite normalization
matrix F. Neither its invertibility nor the squareness of the amplitude
is needed for the integral identity.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix MeasureTheory Real
open scoped Matrix ComplexOrder

variable {I R D : Type}

/-- Entrywise holomorphy in a neighborhood of every point of the disk. -/
def AnalyticMatrix (M : ℂ → Matrix I R ℂ) : Prop :=
  ∀ i r, AnalyticOnNhd ℂ (fun z => M z i r) disk

theorem analytic_const (C : Matrix I R ℂ) : AnalyticMatrix (fun _ => C) :=
  fun _ _ _ _ => analyticAt_const

theorem analytic_value (Q : Matrix I R (Polynomial ℂ)) : AnalyticMatrix (value Q) :=
  fun i r z _ => eval_analytic (Q i r) z

theorem AnalyticMatrix.mul [Fintype R] {M : ℂ → Matrix I R ℂ} {N : ℂ → Matrix R D ℂ}
    (hm : AnalyticMatrix M) (hn : AnalyticMatrix N) :
    AnalyticMatrix (fun z => M z * N z) := by
  intro i d z hz
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ (fun r _ => (hm i r z hz).mul (hn r d z hz))

theorem AnalyticMatrix.sub {M N : ℂ → Matrix I R ℂ}
    (hm : AnalyticMatrix M) (hn : AnalyticMatrix N) :
    AnalyticMatrix (fun z => M z - N z) :=
  fun i r => (hm i r).sub (hn i r)

theorem AnalyticMatrix.trace [Fintype I] {M : ℂ → Matrix I I ℂ} (hm : AnalyticMatrix M) :
    AnalyticOnNhd ℂ (fun z => Matrix.trace (M z)) disk := by
  intro z hz
  simp only [Matrix.trace, diag_apply]
  exact Finset.analyticAt_fun_sum _ (fun i _ => hm i i z hz)

theorem AnalyticMatrix.hasSlope {M : ℂ → Matrix I R ℂ} (hm : AnalyticMatrix M) :
    HasSlope M (slope M) :=
  fun i r => (hm i r 1 one_disk).differentiableAt.hasDerivAt

theorem HasSlope.trace [Fintype I] {M : ℂ → Matrix I I ℂ} {X : Matrix I I ℂ}
    (hm : HasSlope M X) : HasDerivAt (fun z => Matrix.trace (M z)) (Matrix.trace X) 1 := by
  simp only [Matrix.trace, diag_apply]
  exact HasDerivAt.fun_sum (fun i _ => hm i i)

theorem HasSlope.right [Fintype R] {M : ℂ → Matrix I R ℂ} {X : Matrix I R ℂ}
    (hm : HasSlope M X) (C : Matrix R D ℂ) : HasSlope (fun z => M z * C) (X * C) := by
  simpa only [Matrix.mul_zero, add_zero] using hm.mul (slope_const C)

variable [Fintype I] [Fintype R]

/-- Squared Hilbert--Schmidt norm after contraction against a tester. -/
def weight (F : Matrix I I ℂ) (X : Matrix I R ℂ) : ℝ :=
  (trace (F * X * Xᴴ)).re

variable {F : Matrix I I ℂ}

theorem weight_nonneg (hf : F.PosSemidef) (X : Matrix I R ℂ) : 0 ≤ weight F X := by
  rw [weight, trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hf.conjTranspose_mul_mul_same X).trace_nonneg).1

theorem weight_smul (F : Matrix I I ℂ) (c : ℂ) (X : Matrix I R ℂ) :
    weight F (c • X) = ‖c‖ ^ 2 * weight F X := by
  rw [weight, weight, Matrix.mul_smul, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Complex.star_def, Complex.mul_conj,
    trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem trace_swap_re (hf : F.PosSemidef) (X Y : Matrix I R ℂ) :
    (trace (F * X * Yᴴ)).re = (trace (F * Y * Xᴴ)).re := by
  have h := trace_conjTranspose (F * X * Yᴴ)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hf.isHermitian.eq, ← Matrix.mul_assoc, trace_mul_cycle, Complex.star_def] at h
  rw [h, Complex.conj_re]

theorem weight_sub (hf : F.PosSemidef) (X Y : Matrix I R ℂ) :
    weight F (X - Y) = weight F X + weight F Y - 2 * (trace (F * X * Yᴴ)).re := by
  simp only [weight, conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, trace_sub,
    Complex.sub_re, trace_swap_re hf Y X]
  ring

/-- The frequency integral is normalized by the angular-frequency convention. -/
def energy (κ : ℝ) (F : Matrix I I ℂ) (V : ℂ → Matrix I R ℂ) (L : Matrix I R ℂ) : ℝ :=
  (∫ x : ℝ, weight F (V (cayley κ x) - L)) / (2 * π)

theorem energy_eq {κ : ℝ} (hk : 0 < κ) (hf : F.PosSemidef)
    {V : ℂ → Matrix I R ℂ} (hv : AnalyticMatrix V)
    (hn : ∀ z : ℂ, ‖z‖ = 1 → trace (F * V z * (V z)ᴴ) = 1) :
    Integrable (fun x => weight F (V (cayley κ x) - V 1)) ∧
    energy κ F V (V 1) = 2 * κ * (trace (F * slope V * (V 1)ᴴ)).re := by
  let f := fun z => trace (F * V z * (V 1)ᴴ)
  have ha : AnalyticOnNhd ℂ f disk :=
    (((analytic_const F).mul hv).mul (analytic_const (V 1)ᴴ)).trace
  have hd : HasDerivAt f (trace (F * slope V * (V 1)ᴴ)) 1 :=
    ((hv.hasSlope.left F).right (V 1)ᴴ).trace
  rw [← hd.deriv]
  apply boundary_cost hk ha _ (fun _ => weight_nonneg hf _)
  intro x
  dsimp only [f]
  rw [weight_sub hf, weight, weight, hn _ (cayley_norm hk x), hn 1 (by simp),
    Complex.sub_re, Complex.one_re]
  ring

/-- The total turn cost is the real-line integral for the final factor.
This identity holds for all testers of a single synthesized circuit. -/
theorem Factors.integral_cost {P : List Port} {J : Response P} (f : Factors J)
    (h : J.Causal) {G : Register} (t : Tester P G) {κ : ℝ} (hk : 0 < κ) :
    t.cost κ f.synthesize = energy κ t.F (value f.top) (value f.top 1) := by
  have hn : ∀ z : ℂ, ‖z‖ = 1 → trace (t.F * value f.top z * (value f.top z)ᴴ) = 1 := by
    intro z hz
    rw [Matrix.mul_assoc, f.gram hz, t.normalized J h hz]
  rw [f.cost_eq h, (energy_eq hk t.positive (analytic_value f.top) hn).2]

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
