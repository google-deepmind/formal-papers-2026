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

public import Papers.quantum_learning_and_measurement.PaperAuditJensenProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Retaining the finite constant in the product-measurement estimate
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest.Averaging


/-- `exponent` is given by `(n-2)*(n+1)/2`. -/
def exponent (n : ℕ) := (n-2)*(n+1)/2

theorem twice {n : ℕ} (hn : 2 ≤ n) :
    2 * exponent n = (n-2)*(n+1) := by
  have h : 2 ∣ (n-2)*(n+1) := by
    rcases (show 2 ∣ n-2 ∨ 2 ∣ n+1 by omega) with l|r
    · exact dvd_mul_of_dvd_left l _
    · exact dvd_mul_of_dvd_right r _
  exact Nat.mul_div_cancel' h

theorem price_formula {n : ℕ} (hn : 2 ≤ n) :
    price n = 4 * (2 * Real.exp 1) ^ (exponent n) := by
  induction n, hn using Nat.le_induction with
  | base => simp [price, exponent]
  | succ n hn ih =>
    have step : exponent (n+1) = n + exponent n := by
      have h := twice hn
      have j := twice (show 2 ≤ n+1 by omega)
      have t : (n+1-2)*(n+1+1) = 2*n + (n-2)*(n+1) := by
        obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [show 2+m+1-2=m+1 by omega, Nat.add_sub_cancel_left]
        ring
      omega
    rw [price_step hn,ih,step,pow_add]
    ring

/-- `factor` is given by `(2 : ℝ) ^ (1/(n : ℝ)) * (2 * Real.exp 1) ^ ((exponent n : ℝ)/(2*n)) * c
^ (1/(n : ℝ))`. -/
def factor (n : ℕ) (c : ℝ) :=
  (2 : ℝ) ^ (1/(n : ℝ)) * (2 * Real.exp 1) ^ ((exponent n : ℝ)/(2*n)) * c ^ (1/(n : ℝ))

theorem factor_pow {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 0 ≤ c) :
    factor n c ^ (2*n) = price n * c^2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [factor, mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ 2 * Real.exp 1),
    ← Real.rpow_mul_natCast hc]
  rw [show (exponent n : ℝ)/(2*n) * ↑(2*n) = (exponent n : ℝ) by push_cast; field_simp,
    show 1/(n : ℝ) * ↑(2*n) = ((2 : ℕ) : ℝ) by push_cast; field_simp,
    Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,price_formula hn]
  norm_num

theorem sharpened {r c : ℝ} {n : ℕ} (hn : 2 ≤ n) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (h : r ^ n ≤ price n * c ^ 2) :
    Real.sqrt r ≤ factor n c ∧ factor n c ≤ rate n c := by
  have hp : 2*n ≠ 0 := by omega
  have hf : 0 ≤ factor n c := by unfold factor; positivity
  constructor
  · apply (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) hf hp).mp
    rw [factor_pow hn hc, pow_mul, Real.sq_sqrt hr]
    exact h
  · apply (pow_le_pow_iff_left₀ hf (by unfold rate; positivity) hp).mp
    rw [factor_pow hn hc,rate_pow (by omega) hc]
    exact mul_le_mul_of_nonneg_right (price_le hn) (sq_nonneg _)

open MeasureTheory Filter
open scoped Topology
variable {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)]
    {A : Chain X E} {v : E 0} {w : E n}

theorem tighter_product (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hn : 2 ≤ n) (ha : Contracts A) (hm : pointwise A)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    let F := coefficient A v w
    Real.sqrt (squareMean μ F) ≤ factor n (iota μ F) ∧
      factor n (iota μ F) ≤ rate n (iota μ F) := by
  intro F
  exact sharpened hn (iota_nonneg (integral_coefficient ha hm hv hw))
    (integral_nonneg fun _ => sq_nonneg _) (independent_product μ hn ha hm hv hw)

end QuantumLearning.ProductTest.Averaging

end

end Papers.quantum_learning_and_measurement
