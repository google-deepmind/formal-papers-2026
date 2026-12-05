/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.RandomColorVariance
public import Papers.fourier_ten_percent.FourierMatrixConcentration
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Trace moments of sums of centered independent finite-valued Hermitian matrices,
using replacement of one coordinate at a time in the product law. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierMatrixConcentrationExchange

open Matrix Finset RandomColorOpenPath
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator Classical

variable {I Ω H : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
variable [Fintype H] [DecidableEq H]

private def swapSite (i : I) : ((I → Ω) × Ω) ≃ ((I → Ω) × Ω) where
  toFun z := (Function.update z.1 i z.2, z.1 i)
  invFun z := (Function.update z.1 i z.2, z.1 i)
  left_inv z := by simp
  right_inv z := by simp

private theorem detailed_balance (P : Law I Ω) (i : I) (σ : I → Ω) (a : Ω) :
    mass P (Function.update σ i a) * P.p i (σ i) = mass P σ * P.p i a := by
  let t := (univ : Finset I).erase i
  have h (τ : I → Ω) : mass P τ = P.p i (τ i) * ∏ j ∈ t, P.p j (τ j) :=
    (mul_prod_erase univ (fun j => P.p j (τ j)) (mem_univ i)).symm
  have same : (∏ j ∈ t, P.p j (Function.update σ i a j)) = ∏ j ∈ t, P.p j (σ j) := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [h, h σ, same, Function.update_self]
  ring

/-- Unnormalized sum over coordinates of the expectation for a fresh replacement. -/
def resample (P : Law I Ω) (g : (I → Ω) → (I → Ω) → ℝ) : ℝ :=
  ∑ i : I, ∑ z : (I → Ω) × Ω,
    (mass P z.1 * P.p i z.2) * g z.1 (Function.update z.1 i z.2)

theorem resample_swap (P : Law I Ω) (g : (I → Ω) → (I → Ω) → ℝ) :
    resample P (fun σ τ => g τ σ) = resample P g := by
  apply sum_congr rfl
  intro i _
  apply Fintype.sum_equiv (swapSite i)
  rintro ⟨σ,a⟩
  simp [swapSite,detailed_balance]

private theorem resample_add (P : Law I Ω) (f g : (I → Ω) → (I → Ω) → ℝ) :
    resample P (fun σ τ => f σ τ + g σ τ) = resample P f + resample P g := by
  simp only [resample,mul_add,sum_add_distrib]

private theorem resample_mul (P : Law I Ω) (c : ℝ) (f : (I → Ω) → (I → Ω) → ℝ) :
    resample P (fun σ τ => c * f σ τ) = c * resample P f := by
  simp only [resample,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro z _
  ring

private theorem resample_mono (P : Law I Ω) {f g : (I → Ω) → (I → Ω) → ℝ}
    (le : ∀ σ τ, f σ τ ≤ g σ τ) : resample P f ≤ resample P g := by
  exact sum_le_sum fun i _ => sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (le _ _) (mul_nonneg (mass_nonneg P z.1) (P.nonneg i z.2))

/-- Sum of the actual site matrices for an assignment of colors. -/
def sampleSum (X : I → Ω → Matrix H H ℂ) (σ : I → Ω) := ∑ i, X i (σ i)

omit [Fintype Ω] [Fintype H] [DecidableEq H] in
private theorem update_diff (X : I → Ω → Matrix H H ℂ) (σ : I → Ω) (i : I) (a : Ω) :
    sampleSum X σ - sampleSum X (Function.update σ i a) = X i (σ i) - X i a := by
  have h (τ : I → Ω) : sampleSum X τ = X i (τ i) + ∑ j ∈ univ.erase i, X j (τ j) :=
    (add_sum_erase univ (fun j => X j (τ j)) (mem_univ i)).symm
  have same : (∑ j ∈ univ.erase i, X j (Function.update σ i a j)) =
      ∑ j ∈ univ.erase i, X j (σ j) := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [h, h (Function.update σ i a),same,Function.update_self]
  abel

/-- Reorder the finite expectations so that the old assignment is outermost. -/
private theorem resample_group (P : Law I Ω) (g : (I → Ω) → (I → Ω) → ℝ) :
    resample P g = ∑ σ, mass P σ * ∑ i, ∑ a, P.p i a * g σ (Function.update σ i a) := by
  simp only [resample,Fintype.sum_prod_type,mul_assoc,←mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [mul_sum]

/-- Centering gives an exact conditional drift equal to the whole matrix sum. -/
theorem resample_drift (P : Law I Ω) (X : I → Ω → Matrix H H ℂ)
    (center : ∀ i, ∑ a, (P.p i a : ℂ) • X i a = 0)
    (Y : (I → Ω) → Matrix H H ℂ) :
    resample P (fun σ τ => ((sampleSum X σ - sampleSum X τ) * Y σ).trace.re) =
      ∑ σ, mass P σ * ((sampleSum X σ) * Y σ).trace.re := by
  rw [resample_group]
  apply sum_congr rfl
  intro σ _
  congr 1
  have h (i : I) : ∑ a, (P.p i a : ℂ) • (X i (σ i) - X i a) = X i (σ i) := by
    simp only [smul_sub,sum_sub_distrib,←sum_smul,←Complex.ofReal_sum,P.total,Complex.ofReal_one,
      one_smul,center,sub_zero]
  simp_rw [update_diff]
  have linear (i : I) :
      ∑ a, P.p i a * (((X i (σ i) - X i a) * Y σ).trace.re) =
      ((X i (σ i)) * Y σ).trace.re := by
    conv_rhs => rw [←h i]
    simp [Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum,
      smul_eq_mul,Complex.mul_re]
  simp_rw [linear]
  simp only [sampleSum, Matrix.sum_mul, trace_sum,Complex.re_sum]

/-- Pairing the antisymmetric increment with both ends doubles the one-end drift. -/
theorem stein_identity (P : Law I Ω) (X : I → Ω → Matrix H H ℂ)
    (center : ∀ i, ∑ a, (P.p i a : ℂ) • X i a = 0)
    (Y : (I → Ω) → Matrix H H ℂ) :
    resample P (fun σ τ => ((sampleSum X σ - sampleSum X τ) * (Y σ - Y τ)).trace.re) =
      2 * ∑ σ, mass P σ * ((sampleSum X σ) * Y σ).trace.re := by
  let f (σ τ : I → Ω) := ((sampleSum X σ - sampleSum X τ) * Y σ).trace.re
  have dec (σ τ : I → Ω) :
      ((sampleSum X σ - sampleSum X τ) * (Y σ - Y τ)).trace.re = f σ τ + f τ σ := by
    dsimp [f]
    rw [Matrix.mul_sub,trace_sub,Complex.sub_re,← neg_sub (sampleSum X σ) (sampleSum X τ)]
    simp only [Matrix.neg_mul,trace_neg,Complex.neg_re,sub_eq_add_neg]
  simp_rw [dec]
  rw [resample_add,resample_swap P f]
  rw [show resample P f = _ from resample_drift P X center Y]
  ring

/-- Expected change-of-one-coordinate square, conditional on the current assignment,
summed over coordinates. -/
def squareSum (P : Law I Ω) (X : I → Ω → Matrix H H ℂ) (σ : I → Ω) :=
  ∑ i, ∑ a, (P.p i a : ℂ) • (X i (σ i) - X i a)^2

private theorem square_identity (P : Law I Ω) (X : I → Ω → Matrix H H ℂ)
    (Y : (I → Ω) → Matrix H H ℂ) :
    resample P (fun σ τ => ((sampleSum X σ - sampleSum X τ)^2 * (Y σ + Y τ)).trace.re) =
      2 * ∑ σ, mass P σ * ((squareSum P X σ) * Y σ).trace.re := by
  let f (σ τ : I → Ω) := ((sampleSum X σ - sampleSum X τ)^2 * Y σ).trace.re
  have dec (σ τ : I → Ω) :
      ((sampleSum X σ - sampleSum X τ)^2 * (Y σ + Y τ)).trace.re = f σ τ + f τ σ := by
    dsimp [f]
    rw [Matrix.mul_add,trace_add,Complex.add_re,← neg_sub (sampleSum X σ) (sampleSum X τ),neg_sq]
  simp_rw [dec]
  rw [resample_add,resample_swap P f,←two_mul,resample_group]
  congr 1
  apply sum_congr rfl
  intro σ _
  congr 1
  simp only [f,update_diff,squareSum,Matrix.sum_mul,trace_sum,Complex.re_sum,Matrix.smul_mul,
    trace_smul,smul_eq_mul,Complex.re_ofReal_mul]

omit [DecidableEq H] in
private theorem psd_trace {M : Matrix H H ℂ} (h : M.PosSemidef) : 0 ≤ M.trace.re := by
  classical
  simp only [trace,Complex.re_sum]
  apply sum_nonneg
  intro i _
  have hi := (Complex.le_def.mp (h.2 (Pi.single i 1))).1
  simpa [mulVec_single_one, ←Pi.single_star] using hi

private theorem trace_even_cap {S A : Matrix H H ℂ} {v : ℝ} (hs : S.IsHermitian)
    (hc : ((v:ℂ) • (1:Matrix H H ℂ) - A).PosSemidef) (p : ℕ) :
    (A * S^(2*p)).trace.re ≤ v * (S^(2*p)).trace.re := by
  have nonneg := psd_trace (hc.conjTranspose_mul_mul_same (S^p))
  rw [(hs.pow p).eq,trace_mul_cycle,←pow_add,←two_mul] at nonneg
  rw [trace_mul_comm] at nonneg
  simpa [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,
    Complex.re_ofReal_mul,sub_nonneg] using nonneg

/-- Unnormalized trace moment of the sum of independent Hermitian matrices. -/
def traceMoment (P : Law I Ω) (X : I → Ω → Matrix H H ℂ) (p : ℕ) : ℝ :=
  ∑ σ, mass P σ * ((sampleSum X σ)^(2*p)).trace.re

/-- The finite-product exchangeable-pair moment recursion. Its deterministic hypothesis
controls each resampling square in aggregate and allows noncommuting summands. -/
theorem traceMoment_step (P : Law I Ω) (X : I → Ω → Matrix H H ℂ)
    (herm : ∀ i a, (X i a).IsHermitian)
    (center : ∀ i, ∑ a, (P.p i a : ℂ) • X i a = 0)
    {v : ℝ} (cap : ∀ σ, ((v:ℂ) • (1:Matrix H H ℂ) - squareSum P X σ).PosSemidef)
    (p : ℕ) :
    traceMoment P X (p+1) ≤ (2*(p:ℝ)+1) * v * traceMoment P X p := by
  let S := sampleSum X
  have hs (σ : I → Ω) : (S σ).IsHermitian := by
    unfold Matrix.IsHermitian S sampleSum
    simp only [conjTranspose_sum, (herm _ _).eq]
  have hi := resample_mono P (fun σ τ => FourierMatrixConcentration.trace_power_difference (hs σ)
      (hs τ) p)
  rw [resample_mul,square_identity] at hi
  have stein := stein_identity P X center (fun σ => (S σ)^(2*p+1))
  change resample P _ = 2 * ∑ σ, mass P σ * (S σ * S σ^(2*p+1)).trace.re at stein
  simp_rw [←pow_succ', show 2*p+1+1 = 2*(p+1) by omega] at stein
  rw [stein] at hi
  have order : (∑ σ, mass P σ * (squareSum P X σ * S σ^(2*p)).trace.re) ≤
      v * traceMoment P X p := by
    unfold traceMoment
    rw [mul_sum]
    apply sum_le_sum
    intro σ _
    simpa only [mul_left_comm] using
      mul_le_mul_of_nonneg_left (trace_even_cap (hs σ) (cap σ) p) (mass_nonneg P σ)
  have bounds := mul_le_mul_of_nonneg_left order (show 0 ≤ 2*(p:ℝ)+1 by positivity)
  change (∑ σ, mass P σ * (S σ^(2*(p+1))).trace.re) ≤ _
  linarith

/-- Dimension times a power of the deterministic matrix resampling variance scale. -/
theorem traceMoment_bound (P : Law I Ω) (X : I → Ω → Matrix H H ℂ)
    (herm : ∀ i a, (X i a).IsHermitian)
    (center : ∀ i, ∑ a, (P.p i a : ℂ) • X i a = 0)
    {v : ℝ} (hv : 0 ≤ v) (cap : ∀ σ, ((v:ℂ) • (1:Matrix H H ℂ) - squareSum P X σ).PosSemidef)
    (p : ℕ) :
    traceMoment P X p ≤ (Fintype.card H : ℝ) * (2 * p * v)^p := by
  have aux (k : ℕ) (hk : k ≤ p) :
      traceMoment P X k ≤ (Fintype.card H : ℝ) * (2 * p * v)^k := by
    induction k with
    | zero =>
      simp [traceMoment,←sum_mul]
      have ht : (∑ σ : I → Ω, mass P σ) = 1 := by
        convert mass_one P using 1
        exact Finset.sum_congr (by ext σ; simp) (fun _ _ => rfl)
      calc
        _ = (1:ℝ) * Fintype.card H := congrArg (· * (Fintype.card H : ℝ)) ht
        _ ≤ _ := by simp
    | succ k ih =>
      have step := traceMoment_step P X herm center cap k
      have cmp : (2*(k:ℝ)+1)*v ≤ (2*p)*v := by
        apply mul_le_mul_of_nonneg_right _ hv
        have : (k:ℝ)+1 ≤ p := by exact_mod_cast hk
        linarith
      calc
        _ ≤ _ := step
        _ ≤ ((2*(k:ℝ)+1)*v) * ((Fintype.card H : ℝ) * (2 * p * v)^k) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
        _ ≤ (2*p*v) * ((Fintype.card H : ℝ) * (2 * p * v)^k) :=
          mul_le_mul_of_nonneg_right cmp (by positivity)
        _ = _ := by rw [pow_succ]; ring
  exact aux p le_rfl

/-- Product-law operator-norm tail from the Loewner bound on the conditional sum of
replacement squares. The dimension enters only as a prefactor. -/
theorem operatorNormTail (P : Law I Ω) (X : I → Ω → Matrix H H ℂ)
    (herm : ∀ i a, (X i a).IsHermitian)
    (center : ∀ i, ∑ a, (P.p i a : ℂ) • X i a = 0)
    {v : ℝ} (hv : 0 ≤ v) (cap : ∀ σ, ((v:ℂ) • (1:Matrix H H ℂ) - squareSum P X σ).PosSemidef)
    (p : ℕ) (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    (∑ σ ∈ univ.filter (fun σ => t ≤ ‖sampleSum X σ‖), mass P σ) ≤
      (Fintype.card H : ℝ) * (2 * p * v)^p / t^(2*p) := by
  have hs (σ : I → Ω) : (sampleSum X σ).IsHermitian := by
    unfold Matrix.IsHermitian sampleSum
    simp only [conjTranspose_sum,(herm _ _).eq]
  apply (le_div_iff₀ (pow_pos ht _)).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ σ ∈ univ.filter (fun σ => t ≤ ‖sampleSum X σ‖),
        mass P σ * ‖sampleSum X σ‖^(2*p) := by
      apply sum_le_sum
      intro σ h
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le (mem_filter.mp h).2 _)
          (mass_nonneg P σ)
    _ ≤ ∑ σ, mass P σ * ‖sampleSum X σ‖^(2*p) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro σ _ _
      exact mul_nonneg (mass_nonneg P σ) (pow_nonneg (norm_nonneg _) _)
    _ ≤ traceMoment P X p := sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (FourierMatrixConcentration.norm_pow_le_trace (hs σ) p hp)
          (mass_nonneg P σ)
    _ ≤ _ := traceMoment_bound P X herm center hv cap p

end FourierMatrixConcentrationExchange

end

end Papers.fourier_ten_percent
