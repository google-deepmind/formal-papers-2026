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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteProduct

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

open scoped Classical in
theorem finite_cover (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (hy : ∀ y, Physical p (Y' y)) (hm : Measurable Y') (hd : 0 < δ) :
    ∃ (Γ : Type) (_ : Fintype Γ) (u : I → Γ) (C : Γ → Sq p ℂ),
      (∀ i, MeasurableSet {y | u y = i}) ∧
      (∀ i, Physical p (C i)) ∧ (∀ y, ‖Y' y - C (u y)‖ < δ) := by
  have := populated hi ho
  obtain ⟨s,hs,hf,hb⟩ := Metric.finite_approx_of_totallyBounded
    (Reuse.Fit.compact_processes (zero_trace p)).totallyBounded δ hd
  let : Fintype s := hf.fintype
  let u (y : I) (i : s) : Bool := if ‖Y' y - i.val‖ < δ then true else false
  let C (b : s → Bool) : Sq p ℂ := if h : ∃ i, b i = true then h.choose.val else 1
  refine ⟨s → Bool,inferInstance,u,C,?_,?_,?_⟩
  · intro b
    have he : {y | u y = b} = ⋂ i, {y | u y i = b i} := by
      ext
      simp only [Set.mem_ofPred_eq,Set.mem_iInter,funext_iff]
    rw [he]
    apply MeasurableSet.iInter
    intro i
    have hu : Measurable (fun y => u y i) :=
      Measurable.ite (measurableSet_lt (hm.sub_const i.val).norm measurable_const)
        measurable_const measurable_const
    exact measurableSet_eq_fun hu measurable_const
  · intro b
    apply (physical_iff hi ho).mpr
    unfold C
    split
    · exact hs (Subtype.property _)
    · exact proc_one _
  · intro y
    obtain ⟨Z,hz,he⟩ := Set.mem_iUnion₂.mp (hb (hy y).proc)
    rw [Metric.mem_ball,dist_eq_norm] at he
    have hu : ∃ i, u y i = true := ⟨⟨Z,hz⟩,ite_eq_left he⟩
    rw [show C (u y) = hu.choose.val from dite_eq_left hu]
    have hb' := hu.choose_spec
    simpa only [u,ite_eq_left_iff,Bool.false_eq_true,imp_false,not_not] using hb'

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
