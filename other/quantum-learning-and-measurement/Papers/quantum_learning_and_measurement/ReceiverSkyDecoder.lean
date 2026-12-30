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

public import Papers.quantum_learning_and_measurement.ReceiverSkyReplay

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A quantum memory that recreates both labelled laws needs three dimensions
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

variable {V H A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype A]

/-- The signals are ensembles of subnormalized vectors. No classical side record is kept. -/
def decodeLaw (u : Pointer → A → V) (M : Instrument V H Pointer) (i j : Pointer) :=
  ∑ k, ‖M.op j (u i k)‖^2

lemma decode_law {u : Pointer → A → V} (hn : ∀ i, ∑ k, ‖u i k‖ ^ 2 = 1)
    (M : Instrument V H Pointer) (i : Pointer) : Law (decodeLaw u M i) := by
  constructor
  · exact fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  unfold decodeLaw
  rw [Finset.sum_comm]
  simp only [M.total,hn]

lemma nonzero_codewords {u : Pointer → A → V} {M : Instrument V H Pointer}
    (he : decodeLaw u M = pointe) (i : Pointer) :
    ∃ v : V, M.op i v ≠ 0 ∧ ∀ j : Pointer, j ≠ i → M.op j v = 0 := by
  have h : decodeLaw u M i i ≠ 0 := by rw [he]; simp [pointe]
  obtain ⟨k,hk,hkn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨u i k,fun hh => hkn (by rw [hh,norm_zero]; norm_num),?_⟩
  intro j hj
  have ha : ‖M.op j (u i k)‖^2 ≤ decodeLaw u M i j :=
    Finset.single_le_sum (fun a _ => sq_nonneg ‖M.op j (u i a)‖) hk
  rw [he,pointe,ite_eq_right (Ne.symm hj)] at ha
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ha (sq_nonneg _)))

lemma separate_independent {v : Pointer → V} {M : Instrument V H Pointer}
    (h : ∀ i, M.op i (v i) ≠ 0 ∧ ∀ j : Pointer, j ≠ i → M.op j (v i) = 0) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have ha := congrArg (M.op j) hg
  rw [map_sum,map_zero,Finset.sum_eq_single j] at ha
  · rw [map_smul,smul_eq_zero] at ha
    exact ha.resolve_right (h j).1
  · intro i _ hi
    rw [map_smul,(h i).2 j (Ne.symm hi),smul_zero]
  simp

theorem memory_floor [FiniteDimensional ℂ V]
    {u : Pointer → A → V} (hn : ∀ i, ∑ k, ‖u i k‖ ^ 2 = 1)
    {M : Instrument V H Pointer} {z : ℝ} (hz : 0 < z) (hu : z < 1)
    (h : replay (symbol z) (decodeLaw u M)) :
    3 ≤ Module.finrank ℂ V := by
  have he := replay_identity (decode_law hn M) h hz hu
  choose v hv using nonzero_codewords he
  have he' := (separate_independent hv).fintype_card_le_finrank
  simpa [Pointer] using he'

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
