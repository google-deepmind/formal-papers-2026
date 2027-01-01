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

public import Papers.quantum_learning_and_measurement.ReceiverProbability
public import Papers.quantum_learning_and_measurement.ReceiverSigned
public import Papers.quantum_learning_and_measurement.ReceiverResiduals

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# All finite readouts on one retained control
-/

noncomputable section
namespace QuantumLearning.Receiver

open _root_.Papers.quantum_learning_and_measurement.Phase GuardedPhase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

/-- Fields of `Instrument` for all finite readouts on one retained control: `panel`, `setting`,
`arms`, `readout`, `physical`, `positive`, `complete`. -/
structure Instrument (n m : ℕ) where
  /-- `Instrument.panel` has type `Fin n → Panel`. -/
  panel : Fin n → Panel
  /-- `Instrument.setting` has type `Fin n → Orientation`. -/
  setting : Fin n → Orientation
  /-- `Instrument.arms` has type `Fin n → Mat Wire`. -/
  arms : Fin n → Mat Wire
  /-- `Instrument.readout` has type `Fin m → Mat Q`. -/
  readout : Fin m → Mat Q
  /-- `Instrument.physical` has type `∀ i, cross channelSpace (arms i)`. -/
  physical : ∀ i, cross channelSpace (arms i)
  /-- `Instrument.positive` has type `∀ y, (readout y).PosSemidef`. -/
  positive : ∀ y, (readout y).PosSemidef
  /-- `Instrument.complete` has type `∑ y, readout y = 1`. -/
  complete : ∑ y, readout y = 1

variable {n m : ℕ}

/-- `Instrument.rates` is given by `(B.setting i).rate (B.panel i) d`. -/
def Instrument.rates (B : Instrument n m) (d : Direction) (i : Fin n) :=
  (B.setting i).rate (B.panel i) d

/-- `Instrument.law` is given by `finalLaw fading (B.rates d) B.arms (B.readout y)`. -/
def Instrument.law (B : Instrument n m) (d : Direction) (y : Fin m) :=
  finalLaw fading (B.rates d) B.arms (B.readout y)

/-- `Instrument.nominal` is given by `rp (B.readout y) (state (coherence fading B.arms))`. -/
def Instrument.nominal (B : Instrument n m) (y : Fin m) :=
  rp (B.readout y) (state (coherence fading B.arms))

theorem Instrument.zero (B : Instrument n m) (d : Direction) (y : Fin m) :
    B.law d y 0 = B.nominal y := finalLaw_zero _ _ _ _

theorem Instrument.probabilities (B : Instrument n m) (d : Direction) (t : ℝ) :
    (∀ y, 0 ≤ B.law d y t) ∧ ∑ y, B.law d y t = 1 := by
  refine ⟨fun y => ?_,state_sum B.complete _⟩
  apply rp_nonneg (B.positive y)
  apply state_psd
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => (B.physical i).disk (phaseAt_valid (fading_valid i) _ _)

theorem Instrument.admissible {fit : Point} {ds : List ℕ} {q : ℝ} (B : Instrument n m)
    (hu : Covers fit (List.ofFn B.panel) ds) (hb : PriceBound ds q) :
    LawControl q (B.law (residual fit)) := by
  have hl := hu.length.symm.trans (List.length_ofFn (f := B.panel))
  obtain ⟨x,rfl⟩ := of_length hl
  obtain ⟨L,hc,hq⟩ := controls_budget (d := B.rates (residual fit)) hb rfl
    (fun i => hu.rate i (B.setting i)) B.physical
  exact controls_law fading_valid B.physical B.positive B.complete hc hq

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
