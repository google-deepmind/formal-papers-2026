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

public import Papers.quantum_learning_and_measurement.WordSpectralInstrument

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Every joint law for two unitary channels, at every call count, from parallel queries
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
    QuantumLearning.GatePair Real

variable {m : ℕ} {n q d : Type} [Fintype n] [DecidableEq n] [Fintype q] [Fintype d]
  {U V : Mat n} {A : Matrix q (Slots m n) ℂ}
variable {H : q → Mat (Slots m n)} {B : Strategy m n}

open scoped Kronecker

/-- `observed` is given by `(processing (B:=B) R X j j).re`. -/
def observed (B : Strategy m n)
    (R : Matrix ((q × Slots m n) × Bool × Result B) (Result B) ℂ) (X : Mat n) (j : q) :=
  (processing (B:=B) R X j j).re

omit [Fintype q] in
lemma observation {R : Matrix ((q × Slots m n) × Bool × Result B) (Result B) ℂ}
    {s : Ket (Bool × Result B)} (hp : ∀ j, (H j).PosSemidef) (hs : ‖s‖ = 1)
    (h : act R (emitted B U) = tensorKet (homogeneous (liftTest H) U) s) (j : q) :
    observed B R U j = rp (H j) (copies m (choiOp U)) := by
  rw [observed,processing,h,marginal_tensor _ hs,projector,← total_pure,pin hp]
  rfl

theorem Universal.outcomes (h : Universal U V B) (ht : JointTester H) :
    ∃ R : Matrix ((q × Slots m n) × Bool × Result B) (Result B) ℂ, Rᴴ * R = 1 ∧
      (∀ j, observed B R U j = rp (H j) (copies m (choiOp U))) ∧
      ∀ j, observed B R V j = rp (H j) (copies m (choiOp V)) := by
  obtain ⟨R,s,t,hr,hs,ht',hx,hy⟩ := h (liftTest H) (purified ht)
  exact ⟨R,hr,observation ht.positive hs hx,observation ht.positive ht' hy⟩

omit [DecidableEq n] in
lemma physically_parallel (B : Strategy m n) (X : Mat n) :
    emitted B X = act ((copies m X) ⊗ₖ (1 : Mat B.register)) (pureVec B.input) := by
  rw [emitted,Probe.state,pureKet_act]
  rfl

theorem two_unitaries [Nonempty n] (m : ℕ) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ∃ B : Strategy m n, ‖pureVec B.input‖ = 1 ∧
      (∀ X : Mat n, emitted B X = act ((copies m X) ⊗ₖ (1 : Mat B.register)) (pureVec B.input)) ∧
      ∀ {q : Type} [Fintype q] (H : q → Mat (Slots m n)), JointTester H →
      ∃ R : Matrix ((q × Slots m n) × Bool × Result B) (Result B) ℂ, Rᴴ * R = 1 ∧
        (∀ j, observed B R U j = rp (H j) (copies m (choiOp U))) ∧
        ∀ j, observed B R V j = rp (H j) (copies m (choiOp V)) := by
  obtain ⟨B,hB⟩ := universal_repeated m hu hv
  exact ⟨B,B.input_unit,physically_parallel B,fun _ h => hB.outcomes h⟩

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
