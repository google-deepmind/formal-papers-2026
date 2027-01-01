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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteAllPorts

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

/-- `deletion` is given by `Matrix.of fun i x => (1 : Mat G) g x.1 * (1 : Mat D) i x.2`. -/
def deletion (D : Type) [DecidableEq D] (g : G) : Matrix D (G × D) ℂ :=
  Matrix.of fun i x => (1 : Mat G) g x.1 * (1 : Mat D) i x.2

omit [Nonempty G] in
lemma deletion_tp : ∑ g : G, (deletion D g)ᴴ * deletion D g = 1 := by
  ext ⟨g,i⟩ ⟨f,j⟩
  simp [deletion, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, mul_ite,
    ite_and, eq_comm]
  split_ifs <;> rfl

omit [Nonempty G] in
lemma discard_entry (Z : Mat (M × G × D)) (i j : M) (x y : D) :
    instrument (fun g : G => onRight M (deletion D g)) Z (i,x) (j,y) =
      ∑ g, Z (i,g,x) (j,g,y) := by
  rw [instrument, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [onRight, deletion, Matrix.mul_apply, Matrix.one_apply, ite_mul, mul_ite,
    Fintype.sum_prod_type]

/-- `forget` is given by `Matrix.of fun i j => ∑ g, Z (i.1,g,i.2) (j.1,g,j.2)`. -/
def forget (Z : Mat (M × G × D)) : Mat (M × D) :=
  Matrix.of fun i j => ∑ g, Z (i.1,g,i.2) (j.1,g,j.2)

omit [Nonempty G] [Nonempty B] in
theorem discard_local {σ : Mat (B × P) → Mat (M × G × D)}
    (h : Interaction root R pending k n (fun X => forget (σ X)) q) :
    Interaction root R pending k n σ q := by
  let μ : Measure PUnit := Measure.dirac PUnit.unit
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have he : Interaction root R pending k n σ
      (fun X s => ∫ _ : PUnit, q X s ∂μ) := by
    apply Interaction.branch (q := fun _ => q) μ (fun _ => deletion D)
    · exact integrable_const _
    · simp [deletion_tp]
    · exact fun _ _ _ => integrable_const _
    · intro _
      have ht : (fun X => instrument (fun g : G => onRight M (deletion D g)) (σ X)) =
          fun X => forget (σ X) := by
        funext X
        ext ⟨i,x⟩ ⟨j,y⟩
        exact discard_entry _ _ _ _ _
      rw [ht]
      exact h
  simpa using he

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
