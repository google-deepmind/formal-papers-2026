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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteTerminal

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
open MeasureTheory Block.Learn
variable {I : Type} [MeasurableSpace I] {t : ℕ}
  {Z W : Sq p ℂ}
variable {q : List Port} {H' K' : Sq (a :: p) ℂ}
  {i : a.input} {o : a.output}

theorem map_single (S : Sq p ℂ → Sq q ℂ) (E : Sq q ℂ → Sq p ℂ)
    (hs : ∀ X, Phase.proc (portSpace p) X → Phase.proc (portSpace q) (S X))
    (he : ∀ F, F.PosSemidef → (E F).PosSemidef)
    (hr : ∀ X, Phase.proc (portSpace p) X → ∀ F, rp X (E F) = rp (S X) F)
    {P : Ω → Sq q ℂ → ℝ} (hp : CalibrationDecisions.single (portSpace q) Ω P) :
    ∃ Q, CalibrationDecisions.single (portSpace p) Ω Q ∧
      ∀ X, Phase.proc (portSpace p) X → ∀ y, Q y X = P y (S X) := by
  obtain ⟨F,hf,ht,rfl⟩ := hp
  have h (y : Ω) := he _ (hf y)
  refine ⟨fun y X => rp (E (F y)) X, ⟨_,h,?_,rfl⟩,?_⟩
  · apply (tester_iff (Matrix.nonneg_iff_posSemidef.mp
      (Finset.sum_nonneg (fun y _ => Matrix.nonneg_iff_posSemidef.mpr (h y))))).mpr
    intro X hx
    rw [rp_sum]
    simp_rw [hr X hx]
    rw [← rp_sum]
    exact (tester_iff ht.1).mp ht _ (hs X hx)
  · intro X hx y
    exact (rp_comm _ _).trans ((hr X hx _).trans (rp_comm _ _))

theorem map_contraction [Nonempty (history p)] [Nonempty (history q)]
    (S : Sq p ℂ → Sq q ℂ) (E : Sq q ℂ → Sq p ℂ)
    (hs : ∀ X, Phase.proc (portSpace p) X → Phase.proc (portSpace q) (S X))
    (he : ∀ F, F.PosSemidef → (E F).PosSemidef)
    (hr : ∀ X, Phase.proc (portSpace p) X → ∀ F, rp X (E F) = rp (S X) F)
    (hz : Phase.proc (portSpace p) Z) (hw : Phase.proc (portSpace p) W) :
    tAll (portSpace q) 1 (S Z) (S W) ≤ tAll (portSpace p) 1 Z W := by
  obtain ⟨Ω,_,P,hp,ht⟩ := (single_max (zero_trace q) (hs Z hz) (hs W hw)).1
  obtain ⟨Q,hq,h⟩ := map_single S E hs he hr hp
  refine (single_max (zero_trace p) hz hw).2 ⟨Ω,inferInstance,Q,hq,?_⟩
  simpa only [variation,h Z hz,h W hw] using ht

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
