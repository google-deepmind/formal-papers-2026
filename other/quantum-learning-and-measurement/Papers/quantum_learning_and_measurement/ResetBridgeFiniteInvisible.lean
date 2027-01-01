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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteErase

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
open MeasureTheory Block.Learn
variable {I M D T' P G : Type} [Fintype M] [DecidableEq M]
  [Fintype D] [DecidableEq D] [Fintype T'] [DecidableEq T'] [Nonempty T']
  [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G] [Nonempty G]
  [MeasurableSpace I] {root : Stage P PUnit} {pending : Pending P M}
  {ρ : Mat (B × P) → Mat (M × D)}
  {q : Source B P → Set I → ℝ} {t : ℕ}

/-- `hidden` is given by `onRight M (V ⊗ₖ (1 : Mat D)) * Z * (onRight M (V ⊗ₖ (1 : Mat D)))ᴴ`. -/
def hidden (V : Matrix U G ℂ) (Z : Mat (M × G × D)) : Mat (M × U × D) :=
  onRight M (V ⊗ₖ (1 : Mat D)) * Z * (onRight M (V ⊗ₖ (1 : Mat D)))ᴴ

omit [Fintype U] [Nonempty U] [Nonempty G] [DecidableEq U] [DecidableEq G] in
lemma hidden_entry (V : Matrix U G ℂ) (Z : Mat (M × G × D)) (i j : M) (x y : D) (u : U) :
    hidden V Z (i,u,x) (j,u,y) =
      ∑ f, (∑ g, V u g * Z (i,g,x) (j,f,y)) * star (V u f) := by
  simp [hidden, onRight, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
    ite_mul,mul_ite]

omit [Nonempty U] [Nonempty G] [DecidableEq U] in
theorem invisible (V : Matrix U G ℂ) (hv : Vᴴ * V = 1) (Z : Mat (M × G × D)) :
    forget (hidden V Z) = forget Z := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [forget,Matrix.of_apply,hidden_entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_comm]
  have he (g : G) :
      ∑ u, V u g * Z (i,g,x) (j,f,y) * star (V u f) =
        (1 : Mat G) f g * Z (i,g,x) (j,f,y) := by
    rw [← hv, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by rw [conjTranspose_apply]; ring
  simp only [he, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  simp

omit [Nonempty B] [Nonempty U] [Nonempty G] [DecidableEq U] in
theorem hidden_protocol (V : Matrix U G ℂ) (hv : Vᴴ * V = 1)
    {σ : Mat (B × P) → Mat (M × G × D)}
    (h : Interaction root R pending k n (fun X => forget (hidden V (σ X))) q) :
    Interaction root R pending k n σ q := by
  apply discard_local
  simpa only [invisible V hv] using h

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
