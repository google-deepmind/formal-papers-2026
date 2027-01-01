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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewInstall

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Reuse Reuse.Compete
open QuantumLearning.GatePair QuantumLearning.CombFactor Phase.UnitaryMemory

variable {A B D J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype D] [Fintype J]
  {V : Submodule ℝ (Mat A)} {M : ℝ → Mat A} {X Y Z : Mat A}
  {m n k : ℕ} {L : Set (List ℕ)} {γ : GatePair.Angle}

/-- `bundleOp` is given by `Matrix.of fun i j => ∏ t, K t (i t) (j t)`. -/
def bundleOp (K : Fin n → Matrix B A ℂ) : Matrix (Fin n → B) (Fin n → A) ℂ :=
  Matrix.of fun i j => ∏ t, K t (i t) (j t)

omit [Fintype A] [Fintype B] [DecidableEq A] [Fintype D] in
lemma bundle_star (K : Fin n → Matrix B A ℂ) :
    (bundleOp K)ᴴ = bundleOp (fun t => (K t)ᴴ) := by
  ext i j
  simp only [bundleOp,conjTranspose_apply,of_apply,star_prod]

omit [Fintype A] [DecidableEq A] [Fintype D] in
lemma bundle_mul (G : Fin n → Matrix D B ℂ) (K : Fin n → Matrix B A ℂ) :
    bundleOp G * bundleOp K = bundleOp (fun t => G t * K t) := by
  ext i j
  simp only [bundleOp,Matrix.mul_apply,of_apply]
  rw [Fintype.prod_sum (κ := fun _ => B) (fun t k => G t (i t) k * K t k (j t))]
  simp only [Finset.prod_mul_distrib]

/-- `parallel` in the companion construction. -/
def parallel (T : Operation A B) (n : ℕ) : Operation (Fin n → A) (Fin n → B) where
  aux := Fin n → T.aux
  finite := inferInstance
  op p := bundleOp (fun t => T.op (p t))

omit [Fintype B] [DecidableEq A] in
lemma bundle_sum (K : Fin n → J → Mat B) :
    ∑ p : Fin n → J, bundleOp (fun t => K t (p t)) =
      bundleOp (fun t => ∑ a, K t a) := by
  ext i j
  simp only [Matrix.sum_apply,bundleOp,of_apply]
  exact (Fintype.prod_sum (κ := fun _ => J) (fun t a => K t a (i t) (j t))).symm

omit [DecidableEq A] [Fintype B] in
theorem parallel_push (T : Operation A B) (X : Fin n → Mat A) :
    (parallel T n).push (tensor X) = tensor (fun i => T.push (X i)) := by
  change ∑ p : Fin n → T.aux, bundleOp (fun t => T.op (p t)) *
    bundleOp X * (bundleOp (fun t => T.op (p t)))ᴴ = _
  simp only [bundle_star,bundle_mul]
  exact bundle_sum (fun t a => T.op a * X t * (T.op a)ᴴ)

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
