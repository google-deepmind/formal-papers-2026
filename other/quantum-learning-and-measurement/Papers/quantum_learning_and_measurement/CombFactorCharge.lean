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

public import Papers.quantum_learning_and_measurement.CombFactorPlan

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform reference cost estimates for finite schedules

A pulse's omitted transition energy differs from its infinite-duration
value by at most the scalar tail times the squared input norm. The
squared input norms over a retained tester basis sum to one.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder

variable {P : List Port} {G : Register} {κ : ℝ} {c : Circuit P}

section OneGate
open Pulse Submodule
variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]

/-- `tailCost` in uniform reference cost estimates for finite schedules. -/
def tailCost (T : ℝ) : Pulse.SimpleTrain (Ket B) → ℝ
  | [] => 0
  | (a,_) :: l => tailCost T l + |2 * primitive a.val.im T - 2 * a.val.im|

theorem tailCost_tendsto (l : Pulse.SimpleTrain (Ket B)) :
    Tendsto (fun T => tailCost T l) atTop (𝓝 0) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons y l ih =>
    obtain ⟨a, v⟩ := y
    have h := (((primitive_top a.property).const_mul 2).sub_const (2 * a.val.im)).abs
    simpa only [sub_self, abs_zero, add_zero] using! ih.add h

theorem energy_error (T : ℝ) (l : Pulse.SimpleTrain (Ket B)) (v : Ket B) :
    |finiteEnergy T l v - Pulse.energy (expand l) v| ≤ tailCost T l * ‖v‖^2 := by
  induction l with
  | nil => simp [finiteEnergy, expand, Pulse.energy, tailCost]
  | cons y l ih =>
    obtain ⟨a, w⟩ := y
    rw [finiteEnergy, expand_cons, energy_cons, tailCost, add_mul]
    rw [add_comm (2 * a.val.im * _), add_sub_add_comm]
    apply (abs_add_le _ _).trans
    refine add_le_add ih ?_
    rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖(ℂ ∙ w.val).starProjection v‖)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((ℂ ∙ w.val).norm_starProjection_apply_le v) 2)
      (abs_nonneg _)

theorem column_norms (ξ : Matrix A E ℂ) :
    (↑(∑ e, ‖ketColumn ξ e‖^2 : ℝ) : ℂ) = overlap ξ ξ := by
  simp only [overlap_sum, EuclideanSpace.norm_sq_eq, ketColumn,
    Matrix.col_apply, Complex.ofReal_sum, Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']

theorem gate_charge [DecidableEq B] {g : PulseGate A B} {U : ℂ → Matrix B A ℂ}
    (h : g.Implements κ U) (b : B) (n : ℕ) (ξ : Matrix A E ℂ) (hξ : overlap ξ ξ = 1) :
    |(∑ e, (g.cut b n).energy (ketColumn ξ e)) - gateCost κ U ξ| ≤ tailCost n g.pulses := by
  have hs := column_norms ξ
  rw [hξ, ← Complex.ofReal_one] at hs
  have h' := Complex.ofReal_injective hs
  rw [← h.charge, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ e, tailCost n g.pulses * ‖ketColumn ξ e‖^2 := by
      refine sum_le_sum (fun e _ => ?_)
      rw [LiveGate.energy_eq]
      have he := energy_error n g.pulses (g.free (ketColumn ξ e))
      rw [g.free.norm_map] at he
      exact he
    _ = _ := by rw [← Finset.mul_sum, h', mul_one]

end OneGate

theorem tester_input_unit {A E : Type} [Fintype A] [Fintype E]
    (t : Tester P G) (hc : c.Inner) (T : Matrix (A × E) G ℂ) (ht : Isometric T) :
    overlap (incoming T (t.run c 1)) (incoming T (t.run c 1)) = 1 := by
  rw [overlap_incoming _ ht, t.pairing, Matrix.mul_assoc, ← Circuit.response_top]
  exact t.normalized _ hc.causal (by simp)

/-- The same cutoff error bound covers every tester, irrespective of its
private memory dimensions. -/
theorem Plan.charge_tendsto (q : Plan κ c) (hc : c.Inner) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ {G} (t : Tester P G),
      |t.charge κ (q.build n) - t.cost κ c| < ε := by
  induction q with
  | start =>
    intro ε hε
    filter_upwards with n
    intro G t
    cases t
    simpa [build, Tester.charge, Tester.cost] using hε
  | @add P p pre U old g h b ih =>
    intro ε hε
    rw [Circuit.Inner] at hc
    have hε' := half_pos hε
    have hl := (tailCost_tendsto g.pulses).comp tendsto_natCast_atTop_atTop
    filter_upwards [ih hc.1 _ hε', hl.eventually_lt_const hε'] with n hn hn'
    intro G t
    cases t with
    | add _ E prev T ht =>
      rw [build, Tester.charge, Tester.cost, old.tester_reference, add_sub_add_comm]
      apply lt_of_le_of_lt (abs_add_le _ _)
      have hi := tester_input_unit prev hc.1 T ht
      have hle := (gate_charge h b n _ hi).trans_lt hn'
      simpa only [add_halves] using add_lt_add (hn prev) hle

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
