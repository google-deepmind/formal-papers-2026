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

public import Papers.quantum_learning_and_measurement.CombFactorCharge
public import Papers.quantum_learning_and_measurement.CombFactorTruncate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Worst charge of a finite apparatus

Each omitted transition energy is bounded by its full pulse energy.
For an arbitrary apparatus this gives a bound independent of the tester.
Uniform approximation of individual costs therefore controls the peak.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder

variable {P : List Port} {G : Register} {κ : ℝ} {c : Circuit P}

open scoped Matrix.Norms.Elementwise

/-- `actualCosts` is given by `{a | ∃ (G : Register) (t : Tester P G), t.charge κ d = a}`. -/
def actualCosts (κ : ℝ) (d : Apparatus P) : Set ℝ :=
  {a | ∃ (G : Register) (t : Tester P G), t.charge κ d = a}

/-- `peak` is given by `sSup (actualCosts κ d)`. -/
def peak (κ : ℝ) (d : Apparatus P) : ℝ := sSup (actualCosts κ d)

theorem actualCosts_nonempty (ha : inputDim P ≠ 0) (κ : ℝ) (d : Apparatus P) :
    (actualCosts κ d).Nonempty := by
  obtain ⟨t,_⟩ := exists_bell_tester P ha
  exact ⟨_, _, t, rfl⟩

section
open Submodule
variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]

theorem full_pulse_bound (l : Pulse.SimpleTrain (Ket B)) :
    ∃ C : ℝ, ∀ v : Ket B, Pulse.energy (Pulse.expand l) v ≤ C * ‖v‖^2 := by
  induction l with
  | nil => exact ⟨0, fun v => by simp [Pulse.expand, Pulse.energy]⟩
  | cons y l ih =>
    obtain ⟨a,w⟩ := y
    obtain ⟨C,hC⟩ := ih
    refine ⟨2 * a.val.im + C, fun v => ?_⟩
    rw [Pulse.expand_cons, Pulse.energy_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((ℂ ∙ w.val).norm_starProjection_apply_le v) 2)
      (mul_nonneg (by norm_num) a.property.le)) (hC v)

theorem LiveGate.sum_bound [DecidableEq B] (u : LiveGate A B) {C : ℝ}
    (hC : ∀ v, Pulse.energy (Pulse.expand u.program.pulses) v ≤ C * ‖v‖ ^ 2)
    (ξ : Matrix A E ℂ) (hξ : overlap ξ ξ = 1) :
    ∑ e, u.energy (ketColumn ξ e) ≤ C := by
  have hs := column_norms ξ
  rw [hξ, ← Complex.ofReal_one] at hs
  calc
    _ ≤ ∑ e, C * ‖ketColumn ξ e‖^2 := by
      refine sum_le_sum (fun e _ => ?_)
      rw [LiveGate.energy_eq]
      apply (Pulse.finiteEnergy_le _ _ _).trans
      simpa only [LinearIsometry.norm_map] using hC (u.program.free (ketColumn ξ e))
    _ = _ := by rw [← Finset.mul_sum, Complex.ofReal_injective hs, mul_one]

end

theorem actualCosts_bdd (κ : ℝ) (d : Apparatus P) : BddAbove (actualCosts κ d) := by
  induction d with
  | start =>
    refine ⟨0, ?_⟩
    rintro _ ⟨_,t,rfl⟩
    cases t
    exact le_rfl
  | add p pre u ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨B,hB⟩ := full_pulse_bound u.program.pulses
    refine ⟨C+B, ?_⟩
    rintro _ ⟨_,t,rfl⟩
    cases t with
    | add _ E prev T ht =>
      rw [Tester.charge]
      exact add_le_add (hC ⟨_,prev,rfl⟩) (u.sum_bound hB _
        (tester_input_unit prev (pre.rest_inner κ) T ht))

theorem charge_le_peak (d : Apparatus P) (κ : ℝ) (t : Tester P G) :
    t.charge κ d ≤ peak κ d :=
  le_csSup (actualCosts_bdd κ d) ⟨_,t,rfl⟩

theorem peak_close (ha : inputDim P ≠ 0) (hc : c.Inner) {d : Apparatus P} {δ : ℝ}
    (h : ∀ {G} (t : Tester P G), |t.charge κ d - t.cost κ c| < δ) :
    |peak κ d - worstCost κ c| ≤ δ := by
  have h1 : peak κ d ≤ worstCost κ c + δ := by
    apply csSup_le (actualCosts_nonempty ha _ _)
    rintro _ ⟨G,t,rfl⟩
    have ht : t.cost κ c ≤ worstCost κ c := le_csSup (hc.costs_bdd _) ⟨G,t,rfl⟩
    linarith only [ht, (abs_lt.mp (h t)).2]
  have h2 : worstCost κ c ≤ peak κ d + δ := by
    apply csSup_le (costs_nonempty ha _ _)
    rintro _ ⟨G,t,rfl⟩
    linarith only [charge_le_peak d κ t, (abs_lt.mp (h t)).1]
  rw [abs_le]
  constructor <;> linarith

theorem approximate_circuit (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (hc : c.Inner) {ε : ℝ} (he : 0 < ε) :
    ∃ d : Apparatus P, (d.response κ).top 1 = c.response.top 1 ∧
      (∀ z ∈ boundary, dist (c.response.top z) ((d.response κ).top z) < ε) ∧
      (∀ {G} (t : Tester P G), |t.charge κ d - t.cost κ c| < ε) ∧
      |peak κ d - worstCost κ c| ≤ ε := by
  obtain ⟨q⟩ := compile hk ha ho hc
  obtain ⟨n, hn, hn'⟩ := ((Metric.tendstoUniformlyOn_iff.mp (q.uniform hk hc) ε he).and
    (q.charge_tendsto hc ε he)).exists
  exact ⟨q.build n, q.response_reference n, hn, hn', peak_close ha hc hn'⟩

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
