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

public import Papers.quantum_learning_and_measurement.WordSpectralMarginal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact simulation of any Kraus output for either gate by a parallel experiment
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
variable {B : Strategy m n} {L : d → Matrix q (Slots m n) ℂ}

/-- `QuantumNormalized` is given by `∀ X : Mat n, Xᴴ * X = 1 → (operators L (copies m (choiOp
X))).trace = 1`. -/
def QuantumNormalized (L : d → Matrix q (Slots m n) ℂ) :=
  ∀ X : Mat n, Xᴴ * X = 1 → (operators L (copies m (choiOp X))).trace = 1

theorem QuantumNormalized.purify (h : QuantumNormalized L) : OnUnits (stack L) := by
  apply on_units
  intro X hx
  rw [total,← marginal_trace,stacked,h X hx]

/-- Abbreviation for `Batch m n × B.register`. -/
abbrev Result (B : Strategy m n) := Batch m n × B.register

/-- `processing` is given by `marginal (marginal (projector (act R (emitted B X))))`. -/
def processing (R : Matrix ((q × d) × Bool × Result B) (Result B) ℂ) (X : Mat n) : Mat q :=
  marginal (marginal (projector (act R (emitted B X))))

omit [DecidableEq n] [Fintype q] in
lemma processed {R : Matrix ((q × d) × Bool × Result B) (Result B) ℂ}
    {s : Ket (Bool × Result B)} (hs : ‖s‖ = 1)
    (h : act R (emitted B U) = tensorKet (homogeneous (stack L) U) s) :
    processing (B:=B) R U = operators L (copies m (choiOp U)) := by
  rw [processing,h,marginal_tensor _ hs,projector,← total_pure,total,stacked]

theorem Universal.quantum (h : Universal U V B) (hk : QuantumNormalized L) :
    ∃ R : Matrix ((q × d) × Bool × Result B) (Result B) ℂ, Rᴴ * R = 1 ∧
      processing (B:=B) R U = operators L (copies m (choiOp U)) ∧
      processing (B:=B) R V = operators L (copies m (choiOp V)) := by
  obtain ⟨R,s,t,hr,hs,ht,hx,hy⟩ := h (stack L) hk.purify
  exact ⟨R,hr,processed hs hx,processed ht hy⟩

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
