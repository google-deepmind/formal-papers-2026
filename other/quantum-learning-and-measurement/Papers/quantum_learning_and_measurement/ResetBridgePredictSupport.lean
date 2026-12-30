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

public import Papers.quantum_learning_and_measurement.ResetBridgePredictAdaptive

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.CalibrationDecisions
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open QuantumLearning.Block.Lower
variable {G : Type} [Fintype G] [DecidableEq G]
  {r : Mat A → ℝ} {δ η : ℝ}
  {B : Procedures (Mat A)} {Y' : Mat A → Mat G} {H : Ω → Mat A}
open Declared Dyadic
variable {U : Mat A → Mat α} {β : Type} [Fintype β] [DecidableEq β]

omit [DecidableEq α] in
lemma vacant [IsEmpty α] (Z : Mat α) : Z.trace = 0 := by simp [trace]

omit [Nonempty A] in
lemma block_nonempty {W : Mat A → Mat β} (hw : blocks V id n β W) : Nonempty β := by
  obtain ⟨C,hc,_⟩ := hw
  by_contra! h
  have he := hc (fun _ => 1) (fun _ => proc_one V)
  rw [Operation.pairing,Matrix.one_mul,vacant] at he
  exact zero_ne_one he

omit [Fintype α] in
lemma channel_empty [Finite α] {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (K i)] {C : ∀ i, Operation α (K i)}
    (hc : Complete C) (h : ∀ i, IsEmpty (K i)) : IsEmpty α := by
  let _ := Fintype.ofFinite α
  have he := Renewal.preserve hc 1
  have hz (i) : ((C i).push 1).trace = 0 := by
    let _ := h i
    exact vacant _
  simp only [hz,Finset.sum_const_zero,trace_one] at he
  exact Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp he.symm)

omit [Nonempty A] in
lemma empty_protocol (h : Protocol (blocks V id) Ω L U P) (hl : ¬L.Nonempty) :
    IsEmpty α ∧ P = 0 := by
  induction h with
  | measure _ he _ => exact (hl ⟨_,he⟩).elim
  | process hc _ ih =>
    refine ⟨channel_empty hc (fun i => (ih i hl).1),?_⟩
    funext y X
    simp [marginal,fun i => (ih i hl).2]
  | @step α β _ _ _ _ L X Y P i he _ ih =>
    have hh := ih (fun ⟨l,h⟩ => hl ⟨i::l,h⟩)
    obtain ⟨b⟩ := block_nonempty he
    exact ⟨⟨fun a => hh.1.false (a,b)⟩,hh.2⟩

end QuantumLearning.Reset.CalibrationDecisions

end

end Papers.quantum_learning_and_measurement
