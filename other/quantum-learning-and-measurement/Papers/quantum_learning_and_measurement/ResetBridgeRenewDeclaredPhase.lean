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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewDeclaredRates

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open Reuse.Compete MeasureTheory
variable {M : ℝ → Mat A} {l : List ℕ} {r : Mat A → ℝ}

lemma deterministic_gain (hn : n ≤ m) :
    gain (fun _ : Unit => (1:ℝ)) (fun _ => n) m = n := by
  have ht := mean_eq (fun _ : Unit => (1:ℝ)) (fun _ => hn)
  simpa [gain,survival,mean,apply_ite Real.sqrt] using ht

lemma F_step (hl : Schedules m L) (ha : (n::l) ∈ L) :
    (n:ℝ)^2 + F (m-n) (Declared.after L n) ≤ F m L := by
  have he : (Declared.after L n).Nonempty := ⟨l,ha⟩
  have hh := history hl (p := fun _ : Unit => (1:ℝ)) (depth := fun _ => n)
    (fun _ => zero_le_one) (by simp) (fun _ => he)
  simpa [deterministic_gain (permitted hl he).2.1,atEnd] using hh

theorem list_le_F (hl : Schedules m L) (ha : l ∈ L) : Compete.squares l ≤ F m L := by
  induction l generalizing m L with
  | nil => exact F_nonneg _ _
  | cons n l ih =>
    have he : (Declared.after L n).Nonempty := ⟨l,ha⟩
    have hh := ih (permitted hl he).2.2 (show l ∈ Declared.after L n from ha)
    exact (add_le_add le_rfl hh).trans (F_step hl ha)

theorem greatest_range (hl : Schedules m L) :
    (m:ℝ) ≤ greatest L ∧ greatest L ≤ F m L := by
  obtain ⟨l,ha,h⟩ := (greatest_squares hl).1
  refine ⟨?_,h ▸ list_le_F hl ha⟩
  rw [← h,← hl.total l ha,Nat.cast_list_sum]
  exact List.sum_le_sum fun i hi =>
    le_self_pow₀ (by exact_mod_cast hl.positive l ha i hi) (by decide : 2 ≠ 0)

theorem price_order (hl : Schedules m L) (R : ℕ) :
    (m:ℝ) ≤ declaredPrice m R L ∧ declaredPrice m R L ≤ price m R L := by
  have hg := greatest_range hl
  exact ⟨le_add_of_nonneg_right (div_nonneg ((Nat.cast_nonneg _).trans hg.1) (Nat.cast_nonneg _)),
    add_le_add le_rfl (div_le_div_of_nonneg_right hg.2 (Nat.cast_nonneg _))⟩

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
