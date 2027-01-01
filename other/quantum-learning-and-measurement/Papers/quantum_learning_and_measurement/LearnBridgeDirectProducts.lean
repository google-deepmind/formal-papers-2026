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

public import Papers.quantum_learning_and_measurement.LearnBridgeDirectFinite
public import Papers.quantum_learning_and_measurement.LearnBridgeFeedbackBatches

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Summation of directed entropy budgets without a common support assumption
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info
namespace Direct

open ProductTest Calibration
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type} {μ ν : Measure Ω}

open Samples
variable [Fintype X] {P Q : Law X} {c : ℝ}

open scoped Classical in
/-- Fields of `Paid` for summation of directed entropy budgets without a common support
assumption: `ac`, `upper`. -/
structure Paid (P Q : Law X) (c : ℝ) : Prop where
  /-- `Paid.ac` has type `∀ x, P.p x ≠ 0 → Q.p x ≠ 0`. -/
  ac : ∀ x, P.p x ≠ 0 → Q.p x ≠ 0
  /-- `Paid.upper` has type `divergence P Q ≤ c`. -/
  upper : divergence P Q ≤ c

open scoped Classical in
theorem Paid.of_kl [MeasurableSpace X] [MeasurableSingletonClass X] (hc : 0 ≤ c)
    (h : klDiv (record P) (record Q) ≤ ENNReal.ofReal c) : Paid P Q c := by
  have hk := (klDiv_ne_top_iff.mp ((lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne)).1
  rw [finite_kl P Q hk] at h
  exact ⟨fun x => mt ((Direct.ac P Q).mp hk x), (ENNReal.ofReal_le_ofReal_iff hc).mp h⟩

variable {T : Type} [Fintype T] [DecidableEq T] {U : T → Type} [∀ i, Fintype (U i)]

open scoped Classical in
theorem Paid.product {P Q : ∀ i, Law (U i)} {c : T → ℝ}
    (h : ∀ i, Paid (P i) (Q i) (c i)) :
    Paid (independent P) (independent Q) (∑ i, c i) := by
  have hp (y : ∀ i, U i) (hy : (independent P).p y ≠ 0) (i : T) :
      (P i).p (y i) ≠ 0 := (prod_ne_zero_iff.mp hy) i (mem_univ i)
  refine ⟨fun y hy => prod_ne_zero_iff.mpr fun i _ => (h i).ac _ (hp y hy i),?_⟩
  refine le_trans (le_of_eq ?_) (sum_le_sum (s := univ) fun i _ => (h i).upper)
  unfold divergence
  rw [← independent_sum P (fun i => ratio (P i) (Q i)),Law.avg,Law.avg]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : (independent P).p y = 0
  · rw [hy,zero_mul,zero_mul]
  congr 1
  simp only [ratio,independent,← prod_div_distrib]
  exact Real.log_prod fun i _ => div_ne_zero (hp y hy i) ((h i).ac _ (hp y hy i))

variable {Z : Type} {S : Menu Z} {x y : Z} {k : ℕ}

open scoped Classical in
/-- `Rate` is given by `∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P → Paid (P x) (P y) c`. -/
def Rate (S : Menu Z) (x y : Z) (c : ℝ) :=
  ∀ (X : Type) [Fintype X] (P : Z → Law X), S _ P → Paid (P x) (P y) c

open scoped Classical in
theorem Rate.batch (h : Rate S x y c) (D : Batch S k) :
    Paid (D.run x) (D.run y) (k*c) := by
  rw [show (k:ℝ)*c = ∑ _ : Fin k, c by simp]
  exact Paid.product (P := fun j => D.law j x) (Q := fun j => D.law j y)
    (fun j => h _ _ (D.allowed j))


end Direct
end QuantumLearning.Stationary.Info
end

end Papers.quantum_learning_and_measurement
