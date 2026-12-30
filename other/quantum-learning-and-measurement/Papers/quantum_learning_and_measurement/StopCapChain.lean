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

public import Papers.quantum_learning_and_measurement.StopCapTree
public import Papers.quantum_learning_and_measurement.StopFilterReport
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fisher information in the complete ordered record

A second experiment is selected after observing a first record.
The outcome space is the dependent sum of the child outcome spaces,
and its probability is a product.  The proof differentiates the product
itself and handles records of zero nominal mass before summation.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopCap

open StopTail StopFilter

/-- A finite analytic experiment records the durations actually used. -/
structure Experiment where
  /-- `Experiment.Ω` has type `Type`. -/
  Ω : Type
  /-- `Experiment.finite` has type `Fintype Ω`. -/
  finite : Fintype Ω
  /-- `Experiment.prob` has type `Ω → ℝ → ℝ`. -/
  prob : Ω → ℝ → ℝ
  /-- `Experiment.lengths` has type `Ω → Multiset ℕ`. -/
  lengths : Ω → Multiset ℕ
  /-- `Experiment.nonneg` has type `∀ y x, 0 ≤ prob y x`. -/
  nonneg : ∀ y x, 0 ≤ prob y x
  /-- `Experiment.total` has type `∀ x, ∑ y, prob y x = 1`. -/
  total : ∀ x, ∑ y, prob y x = 1
  /-- `Experiment.analytic` has type `∀ y x, AnalyticAt ℝ (prob y) x`. -/
  analytic : ∀ y x, AnalyticAt ℝ (prob y) x

attribute [instance] Experiment.finite

namespace Experiment

/-- `info` is given by `information e.prob`. -/
def info (e : Experiment) : ℝ := information e.prob

/-- `complete` is given by `∀ y x, 0 < e.prob y x → e.lengths y = B`. -/
def complete (e : Experiment) (B : Multiset ℕ) : Prop :=
  ∀ y x, 0 < e.prob y x → e.lengths y = B

/-- `empty` in fisher information in the complete ordered record. -/
def empty : Experiment where
  Ω := Unit
  finite := inferInstance
  prob := fun _ _ => 1
  lengths := fun _ => 0
  nonneg := fun _ _ => zero_le_one
  total := fun _ => Fintype.sum_unique _
  analytic := fun _ _ => analyticAt_const

/-- `bind` in fisher information in the complete ordered record. -/
def bind (e : Experiment) (f : e.Ω → Experiment) : Experiment where
  Ω := Σ y, (f y).Ω
  finite := inferInstance
  prob := fun z x => e.prob z.1 x * (f z.1).prob z.2 x
  lengths := fun z => e.lengths z.1 + (f z.1).lengths z.2
  nonneg := fun z x => mul_nonneg (e.nonneg z.1 x) ((f z.1).nonneg z.2 x)
  total := by
    intro x
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum, Experiment.total, mul_one]
  analytic := fun z x => (e.analytic z.1 x).fun_mul ((f z.1).analytic z.2 x)

variable (e : Experiment)

theorem null_deriv {y : e.Ω} (hz : e.prob y 0 = 0) : deriv (e.prob y) 0 = 0 := by
  have hm : IsLocalMin (e.prob y) 0 :=
    Filter.Eventually.of_forall fun x => hz.trans_le (e.nonneg y x)
  exact hm.hasDerivAt_eq_zero (e.analytic y 0).differentiableAt.hasDerivAt

theorem sum_deriv : ∑ y, deriv (e.prob y) 0 = 0 := by
  have hd := HasDerivAt.fun_sum (u := univ) (A := e.prob)
    (fun y _ => (e.analytic y 0).differentiableAt.hasDerivAt)
  simp only [e.total] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem product_term (y : e.Ω) (f : Experiment) (z : f.Ω) :
    contribution (fun x => e.prob y x * f.prob z x) =
      contribution (e.prob y) * f.prob z 0 +
        2 * deriv (e.prob y) 0 * deriv (f.prob z) 0 + e.prob y 0 * contribution (f.prob z) := by
  rcases (e.nonneg y 0).eq_or_lt with hz | hp
  · simp [contribution, ← hz, e.null_deriv hz.symm]
  rcases (f.nonneg z 0).eq_or_lt with hz | hq
  · simp [contribution, ← hz, f.null_deriv hz.symm]
  unfold contribution
  rw [ite_eq_left (mul_pos hp hq), ite_eq_left hp, ite_eq_left hq,
    deriv_fun_mul (e.analytic y 0).differentiableAt (f.analytic z 0).differentiableAt]
  field_simp
  ring

theorem chain (f : e.Ω → Experiment) :
    (e.bind f).info = e.info + ∑ y, e.prob y 0 * (f y).info := by
  change (∑ z : Σ y, (f y).Ω,
      contribution (fun x => e.prob z.1 x * (f z.1).prob z.2 x)) =
    (∑ y, contribution (e.prob y)) + ∑ y, e.prob y 0 * (f y).info
  rw [Fintype.sum_sigma, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [product_term, sum_add_distrib, ← Finset.mul_sum, Experiment.total,
    sum_deriv, mul_zero, add_zero, mul_one]
  rfl

variable {L t : ℕ} {w : ℕ → ℝ}

/-- One physical filter with a singleton multiset of durations. -/
def gate (ht : Last L w t) : Experiment where
  Ω := Record t
  finite := inferInstance
  prob := law (tail L w) (gates (fun _ => 1)) t
  lengths := fun y => {index y + 1}
  nonneg := StopFilter.nonneg _ _ _
  total := normalized _ ht
  analytic := gates_analytic _ _

theorem gate_info (ht : Last L w t) : (gate ht).info = reward L w :=
  unit_information ht

theorem gate_expect (ht : Last L w t) (f : ℕ → ℝ) :
    (∑ y : Record t, (gate ht).prob y 0 * f (index y)) =
      ∑ j ∈ range L, w j * f j := by
  have he (j : ℕ) (hj : j ∈ range L) :
      (∑ y : Record t, if index y = j then (gate ht).prob y 0 else 0) = w j :=
    duration_zero ht (gates_origin L (fun _ => 1)) (mem_range.mp hj)
  calc
    _ = ∑ y : Record t, ∑ j ∈ range L,
        (if index y = j then (gate ht).prob y 0 else 0) * f j := by
      refine sum_congr rfl fun y _ => ?_
      have hi : index y < L := by
        cases y with
        | inl i => exact i.isLt.trans ht.lt
        | inr _ => exact ht.lt
      simp [ite_mul, hi]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      rw [← Finset.sum_mul, he j hj]

/-- Constructible using real qubit filters and classical selection of
the next filter by the recorded duration. -/
inductive Built (L : ℕ) : Experiment → Prop where
  | done : Built L empty
  | block {t : ℕ} {w : ℕ → ℝ} (ht : Last L w t) (F : ℕ → Experiment)
      (hf : ∀ j, Built L (F j)) :
      Built L ((gate ht).bind (fun y => F (index y)))

end Experiment


end QuantumLearning.StopCap
end

end Papers.quantum_learning_and_measurement
