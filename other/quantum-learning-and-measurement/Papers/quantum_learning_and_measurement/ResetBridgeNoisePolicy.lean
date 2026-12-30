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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseBellman

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Adaptive protocols with fresh preparations between readouts
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

open StopBridge

variable {Ω : Type} [Fintype Ω] {P : Ω → ℝ → ℝ} {L : ℕ}


/-- `fixed` is given by `fun i _ => r i`. -/
def fixed (r : Ω → ℝ) : Ω → ℝ → ℝ := fun i _ => r i

theorem fixed_law {r : Ω → ℝ} (hr : ∀ i, 0 ≤ r i) (ht : ∑ i, r i = 1) :
    Law (fixed r) := by
  refine ⟨fun _ => ⟨fun i _ => hr i,fun _ => differentiableAt_const _⟩,fun _ => ht⟩

theorem fixed_information (r : Ω → ℝ) : StopFilter.information (fixed r) = 0 := by
  unfold fixed
  simp [StopFilter.information,StopFilter.contribution]

/-- Policy in adaptive protocols with fresh preparations between readouts. -/
inductive Policy (v : ℝ) (L : ℕ) :
    ℕ → {Ω : Type} → [Fintype Ω] → (Ω → ℝ → ℝ) → Prop
  | done : Policy v L 0 (fun _ : Unit => fun _ => 1)
  | next {n k : ℕ} (hn : 0 < n) (hl : n ≤ L)
      {ι : Type} [Fintype ι] {Q : ι → ℝ → ℝ} (hq : Experiment v n Q)
      {Ω : ι → Type} [∀ i, Fintype (Ω i)] {P : ∀ i, Ω i → ℝ → ℝ}
      (hp : ∀ i, Policy v L k (P i)) : Policy v L (n+k) (chain Q P)
  | lottery {k : ℕ} {ι : Type} [Fintype ι] {r : ι → ℝ}
      (hr : ∀ i, 0 ≤ r i) (ht : ∑ i, r i = 1)
      {Ω : ι → Type} [∀ i, Fintype (Ω i)] {P : ∀ i, Ω i → ℝ → ℝ}
      (hp : ∀ i, Policy v L k (P i)) : Policy v L k (chain (fixed r) P)

theorem done_law : Law (fun _ : Unit => fun _ : ℝ => (1:ℝ)) :=
  fixed_law (r:=fun _ => 1) (fun _ => zero_le_one) (by simp)

theorem Policy.law (h : Policy v L m P) (hv : Visible v) : Law P := by
  induction h with
  | done => exact done_law
  | next _ _ hq _ ih => exact (hq.law hv).chain ih
  | lottery hr ht _ ih => exact (fixed_law hr ht).chain ih

theorem info_chain {ι : Type} [Fintype ι] {Q : ι → ℝ → ℝ}
    {Ω : ι → Type} [∀ i, Fintype (Ω i)] {P : ∀ i, Ω i → ℝ → ℝ}
    (hq : Law Q) (hp : ∀ i, Law (P i)) :
    StopFilter.information (chain Q P) = StopFilter.information Q +
      ∑ i, Q i 0 * StopFilter.information (P i) := by
  simpa only [observe_one] using hq.info_chain hp 1

theorem chain_upper {ι : Type} [Fintype ι] {Q : ι → ℝ → ℝ}
    {Ω : ι → Type} [∀ i, Fintype (Ω i)] {P : ∀ i, Ω i → ℝ → ℝ}
    (hq : Law Q) (hp : ∀ i, Law (P i)) {a : ℝ}
    (ha : ∀ i, StopFilter.information (P i) ≤ a) :
    StopFilter.information (chain Q P) ≤ StopFilter.information Q + a := by
  rw [info_chain hq hp]
  apply add_le_add_right
  refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ha i)
    ((smooth_of_law hq).nonneg i 0))).trans_eq ?_
  rw [← Finset.sum_mul,hq.total,one_mul]

theorem Policy.upper (h : Policy v L m P) (hv : Visible v) :
    StopFilter.information P ≤ bellman v L m := by
  induction h with
  | done => simp [StopFilter.information,StopFilter.contribution,bellman_zero]
  | @next n k hn hl _ _ _ hq _ _ _ hp ih =>
    refine (chain_upper (hq.law hv) (fun i => (hp i).law hv) ih).trans ?_
    have hb := bellman_step v hn hl (Nat.le_add_right n k)
    rw [Nat.add_sub_cancel_left] at hb
    exact (add_le_add_left (hq.upper hv) _).trans hb
  | lottery hr ht hp ih =>
    have he := chain_upper (fixed_law hr ht) (fun i => (hp i).law hv) ih
    rwa [fixed_information,zero_add] at he

end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
