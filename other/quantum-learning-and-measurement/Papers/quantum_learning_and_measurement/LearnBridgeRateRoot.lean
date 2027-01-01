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

public import Papers.quantum_learning_and_measurement.LearnBridgeProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Recovering the product-test exponent and the stated constant
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {n : ℕ} {X : Fin n → Type*}
  {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)]
  [∀ i, Fintype (X i)] {P : ∀ i, Law (X i)}
  {A : Chain X E} {v : E 0} {w : E n} {c : ℝ}

/-- `rate` is given by `(2 * Real.exp 1)^((n : ℝ)/2) * c^(1/(n : ℝ))`. -/
def rate (n : ℕ) (c : ℝ) := (2 * Real.exp 1)^((n : ℝ)/2) * c^(1/(n : ℝ))

theorem rate_pow (hn : n ≠ 0) (hc : 0 ≤ c) : rate n c ^ (2*n) = loss n * c^2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [rate, mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 2 * Real.exp 1),
    ← Real.rpow_mul_natCast hc]
  rw [show (n : ℝ)/2 * ↑(2*n) = ((n*n : ℕ) : ℝ) by push_cast; ring,
    show 1/(n : ℝ) * ↑(2*n) = ((2 : ℕ) : ℝ) by push_cast; field_simp,
    Real.rpow_natCast, Real.rpow_natCast]
  rfl

theorem rate_bound {r : ℝ} (hn : n ≠ 0) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (h : r ^ n ≤ loss n * c ^ 2) :
    Real.sqrt r ≤ rate n c := by
  apply (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by unfold rate; positivity)
    (show 2*n ≠ 0 by omega)).mp
  rw [rate_pow hn hc, pow_mul, Real.sq_sqrt hr]
  exact h

theorem finite_product (hn : 2 ≤ n) (ha : Contracts A)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hc : 0 ≤ c) (ht : Tested P (coefficient A v w) c) :
    (cube P).avg (fun x => |coefficient A v w x|) ≤
      Real.sqrt ((cube P).avg (fun x => coefficient A v w x ^ 2)) ∧
    Real.sqrt ((cube P).avg (fun x => coefficient A v w x ^ 2)) ≤ rate n c := by
  have hr := (cube P).nonneg (f := fun x => coefficient A v w x ^ 2) (fun _ => sq_nonneg _)
  refine ⟨(Real.le_sqrt (Law.nonneg _ (fun _ => abs_nonneg _)) hr).mpr ?_,
    rate_bound (by omega) hc hr (finite_product_pow hn ha hv hw ht)⟩
  simpa only [sq_abs] using (cube P).avg_square (fun x => |coefficient A v w x|)


end QuantumLearning.ProductTest
end

end Papers.quantum_learning_and_measurement
