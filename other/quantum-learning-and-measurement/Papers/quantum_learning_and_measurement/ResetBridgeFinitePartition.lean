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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteOutcome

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

open MeasureTheory
variable {δ : ℝ} {Y' : I → Sq p ℂ}
open scoped ENNReal
variable {s : Set I} {u : I → Ω}

namespace JointMeasure

variable (J : JointMeasure p n I)

open scoped Classical in
/-- `coarse` is given by `J.op {x | u x = y}`. -/
def coarse (u : I → Ω) (y : Ω) := J.op {x | u x = y}

omit [Fintype Ω] [MeasurableSpace I] in
open scoped Classical in
lemma fibers (u : I → Ω) (s : Finset Ω) :
    (s : Set Ω).PairwiseDisjoint (fun y => {x | u x = y}) := by
  rintro y _ z _ h
  exact Set.disjoint_left.mpr fun _ hy hz => h ((Eq.symm hy).trans hz)

open scoped Classical in
lemma coarse_joint (hu : ∀ y, MeasurableSet {x | u x = y}) :
    Joint p (J.coarse u) := by
  refine ⟨fun y => J.positive _ (hu y),?_⟩
  have ht : (⋃ y ∈ (Finset.univ : Finset Ω), {x | u x = y}) = Set.univ := by
    ext x
    simp
  unfold coarse
  rw [← VectorMeasure.of_biUnion_finset (fibers _ _) (fun y _ => hu y),ht]
  exact J.total

open scoped Classical in
lemma coarse_chance (hu : ∀ y, MeasurableSet {x | u x = y})
    (hz : Physical p Z) (G : Ω → Prop) :
    Block.Learn.chance (productLaw (J.coarse u) Z) G =
      (J.law Z hz).real {x | G (u x)} := by
  let A := Finset.univ.filter G
  have he : {x | G (u x)} = ⋃ y ∈ A, {x | u x = y} := by
    ext x
    simp [A]
  rw [he, measureReal_biUnion_finset (fibers _ _) (fun y _ => hu y)]
  unfold Block.Learn.chance
  exact Finset.sum_congr rfl fun y _ => (J.result hz (hu y)).symm

open scoped Classical in
theorem approximate (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (hy : ∀ y, Physical p (Y' y)) (hm : Measurable Y') (hd : 0 < δ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (F : Ω → Mat (Fin n → history p)) (C : Ω → Sq p ℂ),
      Joint p F ∧ (∀ b, Physical p (C b)) ∧
      ∀ X (hx : Physical p X), (J.law X hx).real {y | Forecast p X (Y' y) ε} ≤
        Block.Learn.chance (productLaw F X) (fun b => Forecast p X (C b) (ε+δ)) := by
  obtain ⟨Ω,_,u,C,hu,hc,h⟩ := finite_cover hi ho hy hm hd
  refine ⟨Ω,inferInstance,J.coarse u,C,J.coarse_joint hu,hc,?_⟩
  intro X hx
  rw [J.coarse_chance hu hx]
  refine measureReal_mono ?_
  intro y he
  exact Forecast.approx he (hy y) (hc (u y)) (h y).le

end JointMeasure

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
