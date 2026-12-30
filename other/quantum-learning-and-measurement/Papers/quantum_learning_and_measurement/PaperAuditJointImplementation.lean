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

public import Papers.quantum_learning_and_measurement.PaperAuditJointApparatus

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The nuisance-robust lottery uses actual instruments and one qubit
-/

noncomputable section
namespace QuantumLearning.Several

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {ι Ω E : Type} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ι → List Port} {slots : Ω → Finset ι}
    {f : E → ∀ i, Sq (P i) ℂ} {D : ∀ i, E →L[ℝ] Sq (P i) ℂ}
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hp : ∀ x i, proc (portSpace (P i)) (f x i))

include ha ho hp
theorem built {Y : Type} [Fintype Y] {Q : Y → E → ℝ}
    (h : Draw (Prepared slots (spaces P) f D) Y Q) :
    Draw (Apparatus slots P f) Y Q := by
  cases h with
  | mix hc hw hs h => exact Draw.mix hc hw hs (fun i => apparatus ha ho hp (h i))

variable [Fintype Ω] [Nonempty Ω]
    {A : Ω → Type} [∀ w, Fintype (A w)]
    {H : ∀ w, A w → Mat (Row (wiresOf P) (slots w))}

theorem implemented [FiniteDimensional ℝ E] (h : Test slots (spaces P) H)
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)
    {Y : (Σ w, A w) → ℝ} {g : E →L[ℝ] ℝ}
    (hy : Calibrated (transcript slots H f) Y g) :
    ∃ (R : Type) (_ : Fintype R) (Q : R → E → ℝ) (Z : R → ℝ),
      Draw (Apparatus slots P f) R Q ∧ StopBridge.Law Q ∧
      nominal Q Z = nominal (transcript slots H f) Y ∧ Calibrated Q Z g ∧
      risk Q Z ≤ 9 * risk (transcript slots H f) Y := by
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  obtain ⟨R,_,Q,Z,hd,h'⟩ := scalar h (fun i => portSpace_traceless _) hp hf hy
  exact ⟨_,_,_,_,built ha ho hp hd,h'⟩

end QuantumLearning.Several
end

end Papers.quantum_learning_and_measurement
