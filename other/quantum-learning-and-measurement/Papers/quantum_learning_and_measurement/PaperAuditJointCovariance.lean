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

public import Papers.quantum_learning_and_measurement.PaperAuditJointImplementation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A physical lottery preserving the complete derivative matrix
-/

noncomputable section
namespace QuantumLearning.Several

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {ι Ω : Type} {p h r : ℕ} [DecidableEq ι]
    {P : ι → List Port} {slots : Ω → Finset ι}
    {f : (Fin p → ℝ) → ∀ i, Sq (P i) ℂ} {D : ∀ i, (Fin p → ℝ) →L[ℝ] Sq (P i) ℂ}
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hp : ∀ x i, proc (portSpace (P i)) (f x i))

variable [Fintype Ω] [Nonempty Ω]
    {A : Ω → Type} [∀ w, Fintype (A w)]
    {H : ∀ w, A w → Mat (Row (wiresOf P) (slots w))}
include ha ho hp
theorem covariance (hc : Test slots (spaces P) H)
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)
    {Y : Fin h → (Σ w, A w) → ℝ} {μ : Fin h → ℝ} {G : Matrix (Fin h) (Fin p) ℝ}
    {V : Matrix (Fin h) (Fin h) ℝ}
    (hy : Joint (transcript slots H f) Y μ G V) (hr : G.rank = r) (hr' : 0 < r) :
    ∃ (R : Type) (_ : Fintype R) (Q : R → (Fin p → ℝ) → ℝ)
        (Z : Fin h → R → ℝ) (W : Matrix (Fin h) (Fin h) ℝ),
      Randomized (Apparatus slots P f) r R Q ∧ StopBridge.Law Q ∧ Joint Q Z μ G W ∧
      W ≤ (9 * (r : ℝ)) • V := by
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  obtain ⟨R,_,Q,Z,W,hd,h'⟩ := vector hc (fun i => portSpace_traceless _) hp hf hy hr hr'
  refine ⟨R,_,Q,Z,W,?_,h'⟩
  cases hd with
  | choose h₀ h => exact Randomized.choose h₀ (fun i => built ha ho hp (h i))

end QuantumLearning.Several
end

end Papers.quantum_learning_and_measurement
