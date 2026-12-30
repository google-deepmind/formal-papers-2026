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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewContinuation

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Reuse Reuse.Compete
open QuantumLearning.GatePair QuantumLearning.CombFactor Phase.UnitaryMemory

variable {A B D J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype D] [Fintype J]
  {V : Submodule ℝ (Mat A)} {M : ℝ → Mat A} {X Y Z : Mat A}
  {m n k : ℕ} {L : Set (List ℕ)} {γ : GatePair.Angle}
variable {G Q : Gram} {ι : Type} [Fintype ι] {P : ι → Gram}
  {H : ι → Mat Bool} {u : ι → Mat A → ℝ} {r : Mat A → ℝ} {v : ℝ}

lemma empty_allowed (hl : Schedules 0 L) : [] ∈ L := by
  obtain ⟨l,hh⟩ := hl.nonempty
  cases l with
  | nil => exact hh
  | cons i l =>
    have hi : (Declared.after L i).Nonempty := ⟨l,hh⟩
    exact ((permitted hl hi).1.not_ge (permitted hl hi).2.1).elim

theorem wins_zero (hl : Schedules 0 L) (V : Submodule ℝ (Mat A)) (M : ℝ → Mat A)
    (γ : GatePair.Angle) : wins V M 0 L γ := by
  intro G Q
  rw [design_zero,GatePair.Tree.terminal]
  exact terminal_score (empty_allowed hl) V G Q _ _

theorem wins_step (h : Rotor V M) (ha : available m L)
    (hs : ∀ i : Fin m, (Declared.after L (duration i)).Nonempty →
      wins V M (m-duration i) (Declared.after L (duration i)) γ) : wins V M m L γ := by
  intro G Q
  obtain ⟨P,p,hP,_,he⟩ := GatePair.Tree.recursion (menu γ ha)
    (subtree γ L) false false ((G.keep false).schur Q)
  choose r hr ht using fun i => continuation h ha (P i) (p i) hs
  apply scored_of_parts hP hr
  rw [unfold_design γ ha]
  exact (Finset.sum_congr rfl fun i _ => ht i).trans he.symm

theorem wins_any (h : Rotor V M) (hl : Schedules m L) (γ : GatePair.Angle) :
    wins V M m L γ := by
  induction m using Nat.strong_induction_on generalizing L with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with hm|hm
    · subst m
      exact wins_zero hl V M γ
    apply wins_step h (active hl hm)
    intro i hi
    exact ih _ (Nat.sub_lt hm (duration_pos _)) (permitted hl hi).2.2

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
