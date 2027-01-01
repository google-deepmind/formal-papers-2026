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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteEffects

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.CombFactor QuantumLearning.Block.Last CalibrationDecisions

variable {p : List Port} {a : Port} {T U A B Ω : Type}
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Ω]
  {pre : Earlier T} {L : Mat T} {X Y H K : Mat (B × T × A)}
  {m k n N R : ℕ} {ε η : ℝ}
variable {e : history p ≃ B × T × A}

lemma zero_trace (p : List Port) : traceless (portSpace p) := by
  intro Z hz
  rw [portSpace_trace p Z hz,Complex.zero_re]

omit [DecidableEq T] [Nonempty T] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B] in
lemma rearrange_variation (e : history p ≃ B × T × A)
    (F : Ω → Mat (B × T × A)) (X Y : Mat (B × T × A)) :
    variation (fun y Z => rp (arrange e (F y)) Z) (arrange e X) (arrange e Y) =
      (∑ y, |Block.Lower.pair (F y) X - Block.Lower.pair (F y) Y|) / 2 := by
  unfold variation
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [abs_sub_comm,arrange_rp,arrange_rp]
  rfl

omit [DecidableEq B] in
theorem Corresponds.distance (h : Corresponds pre e) (hx : pre.Deterministic X)
    (hy : pre.Deterministic Y) :
    pre.dist X Y / 2 = tAll (portSpace p) 1 (arrange e X) (arrange e Y) := by
  classical
  have : Nonempty (history p) := e.nonempty
  have hs := single_max (zero_trace p) ((h X).mp hx) ((h Y).mp hy)
  have hf := Learning.variation_distance hx hy
  apply le_antisymm
  · obtain ⟨Ω, _, F, hh, he⟩ := hf.1
    obtain ⟨hp,ht⟩ := (h.effects F).mp hh
    exact hs.2 ⟨Ω, inferInstance, _, ⟨_,hp,ht,rfl⟩, (rearrange_variation e F X Y).trans he⟩
  · obtain ⟨Ω, _, _, ⟨F, hp, ht, rfl⟩, he⟩ := hs.1
    let G y := arrange e.symm (F y)
    have hG (y : Ω) : arrange e (G y) = F y := reverse e.symm (F y)
    refine hf.2 ⟨Ω, inferInstance, G, (h.effects G).mpr ?_, ?_⟩
    · simp only [hG]
      exact ⟨hp,ht⟩
    · rw [← rearrange_variation e G X Y]
      simp only [hG]
      exact he

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
