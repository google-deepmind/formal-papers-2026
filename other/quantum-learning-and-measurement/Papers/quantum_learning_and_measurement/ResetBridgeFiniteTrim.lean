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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteIsometry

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

/-- `core` in the companion construction. -/
def core : List Port → List Port
  | [] => []
  | a :: p => if Fintype.card a.output = 1 then core p else a :: p

lemma core_suffix (p : List Port) :
    ∃ d, p = d ++ core p ∧ ∀ a ∈ d, Fintype.card a.output = 1 := by
  induction p with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a p ih =>
    rw [core]
    split
    · rename_i h
      obtain ⟨d,hd,he⟩ := ih
      exact ⟨a :: d,congrArg (a :: ·) hd,by simpa using And.intro h he⟩
    · exact ⟨[],rfl,by simp⟩

lemma core_head (ho : outputDim p ≠ 0) :
    core p = [] ∨ ∃ a q, core p = a :: q ∧ 2 ≤ Fintype.card a.output := by
  induction p with
  | nil => exact Or.inl rfl
  | cons a p ih =>
    change Fintype.card a.output * outputDim p ≠ 0 at ho
    obtain ⟨h,h'⟩ := mul_ne_zero_iff.mp ho
    rw [core]
    split
    · exact ih h'
    · exact Or.inr ⟨_,_,rfl,by omega⟩

/-- Trimming in the companion construction. -/
structure Trimming (p q : List Port) where
  /-- `Trimming.fullIn` has type `inputDim p ≠ 0`. -/
  fullIn : inputDim p ≠ 0
  /-- `Trimming.fullOut` has type `outputDim p ≠ 0`. -/
  fullOut : outputDim p ≠ 0
  /-- `Trimming.coreIn` has type `inputDim q ≠ 0`. -/
  coreIn : inputDim q ≠ 0
  /-- `Trimming.coreOut` has type `outputDim q ≠ 0`. -/
  coreOut : outputDim q ≠ 0
  /-- `Trimming.extend` has type `Sq q ℂ → Sq p ℂ`. -/
  extend : Sq q ℂ → Sq p ℂ
  /-- `Trimming.restrict` has type `Sq p ℂ → Sq q ℂ`. -/
  restrict : Sq p ℂ → Sq q ℂ
  /-- `Trimming.extend_cont` has type `Continuous extend`. -/
  extend_cont : Continuous extend
  /-- `Trimming.restrict_cont` has type `Continuous restrict`. -/
  restrict_cont : Continuous restrict
  /-- `Trimming.extend_valid` has type `∀ X, Physical q X → Physical p (extend X)`. -/
  extend_valid : ∀ X, Physical q X → Physical p (extend X)
  /-- `Trimming.restrict_valid` has type `∀ X, Physical p X → Physical q (restrict X)`. -/
  restrict_valid : ∀ X, Physical p X → Physical q (restrict X)
  /-- `Trimming.left` has type `∀ X, restrict (extend X) = X`. -/
  left : ∀ X, restrict (extend X) = X
  /-- `Trimming.right` has type `∀ X, Physical p X → extend (restrict X) = X`. -/
  right : ∀ X, Physical p X → extend (restrict X) = X
  /-- `Trimming.exact_dist` in the companion construction. -/
  exact_dist : ∀ X Y, Physical q X → Physical q Y →
    tAll (portSpace p) 1 (extend X) (extend Y) = tAll (portSpace q) 1 X Y

lemma Trimming.forecast {Z W : Sq q ℂ} (h : Trimming p q) (hz : Physical q Z) (hw : Physical q W) :
    Forecast p (h.extend Z) (h.extend W) ε ↔ Forecast q Z W ε := by
  have := populated h.fullIn h.fullOut
  have := populated h.coreIn h.coreOut
  rw [forecast_iff (h.extend_valid _ hz) (h.extend_valid _ hw),forecast_iff hz hw,
    h.exact_dist _ _ hz hw]

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
