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

public import Papers.quantum_learning_and_measurement.PaperAuditJointScalar
public import Papers.quantum_learning_and_measurement.ResetBridgeCovariance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One lottery preserves the full mean and Jacobian, at a covariance cost of nine times the rank
-/

noncomputable section
namespace QuantumLearning.Several

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision
variable {ι : Type} {p h r : ℕ} {n : ι → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {S : Stream.Spaces n} {f : (Fin p → ℝ) → ∀ i, Mat (n i)} {D : ∀ i, (Fin p → ℝ) →L[ℝ] Mat (n i)}
variable {Ω : Type} [Fintype Ω] {A : Ω → Type} [∀ w, Fintype (A w)]
    [DecidableEq ι] {slots : Ω → Finset ι} {H : ∀ w, A w → Mat (Row n (slots w))}

variable [Nonempty Ω] [∀ i, Nonempty (n i)]
/-- Full Loewner comparison, not a family of separately chosen scalar
experiments. The input processes need not agree at the operating point. -/
theorem vector (ha : Test slots S H)
    (hv : ∀ i, traceless (S i)) (hp : ∀ x i, proc (S i) (f x i))
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)
    {Y : Fin h → (Σ w, A w) → ℝ} {μ : Fin h → ℝ} {G : Matrix (Fin h) (Fin p) ℝ}
    {V : Matrix (Fin h) (Fin h) ℝ}
    (hy : Joint (transcript slots H f) Y μ G V) (hr : G.rank = r) (hr' : 0 < r) :
    ∃ (R : Type) (_ : Fintype R) (Q : R → (Fin p → ℝ) → ℝ)
        (Z : Fin h → R → ℝ) (W : Matrix (Fin h) (Fin h) ℝ),
      Randomized (Prepared slots S f D) r R Q ∧ StopBridge.Law Q ∧ Joint Q Z μ G W ∧
      W ≤ (9 * (r : ℝ)) • V :=
  (simultaneous ha hv hp hf).vector hy hr hr'

end QuantumLearning.Several
end

end Papers.quantum_learning_and_measurement
