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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorArbitrary

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {W I : Type} [MeasurableSpace W] [Fintype I]
  {p : Mat d → Measure W} {L M : ℝ} {t : W → κ → ℝ}

omit [DecidableEq κ] in
theorem loss_uniform (M h : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ box κ M, ∀ v ∈ box κ M, ‖u - v‖ < δ →
      ∀ x ∈ box κ h, |loss u x - loss v x| < ε := by
  have hs : IsCompact (box κ M ×ˢ box κ h) := isCompact_Icc.prod isCompact_Icc
  have hf : Continuous (fun z : (κ → ℝ) × (κ → ℝ) => loss z.1 z.2) := by
    unfold loss
    fun_prop
  obtain ⟨δ,hd,he'⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hf.continuousOn) ε he
  refine ⟨δ,hd,fun u hu v hv hδ x hx => ?_⟩
  have hp : dist (u,x) (v,x) < δ := by
    rw [Prod.dist_eq]
    exact max_lt ((dist_eq_norm u v).trans_lt hδ) ((dist_self x).trans_lt hd)
  exact (Real.dist_eq _ _).symm.trans_lt (he' (u,x) ⟨hu,hx⟩ (v,x) ⟨hv,hx⟩ hp)

omit [DecidableEq κ] in
theorem round (ht : Measurable t) (hb : ∀ y, t y ∈ box κ M)
    (h : ℝ) (he : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (u : W → I) (b : I → κ → ℝ),
      (∀ i, MeasurableSet {y | u y = i}) ∧
      ∀ y, ∀ x ∈ box κ h, |loss (t y) x - loss (b (u y)) x| < ε := by
  classical
  obtain ⟨δ,hd,hδ⟩ := loss_uniform (κ := κ) M h he
  obtain ⟨S,hS,hf,hg⟩ := Metric.finite_approx_of_totallyBounded
    (show IsCompact (box κ M) from isCompact_Icc).totallyBounded δ hd
  let : Fintype S := hf.fintype
  let u (y : W) (z : S) : Bool := if ‖t y - z.val‖ < δ then true else false
  let b (a : S → Bool) : κ → ℝ := if hx : ∃ z, a z = true then hx.choose.val else 0
  refine ⟨S → Bool,inferInstance,u,b,?_,?_⟩
  · intro a
    have hu : {y | u y = a} = ⋂ z, {y | u y z = a z} := by
      ext
      simp only [Set.mem_ofPred_eq,Set.mem_iInter,funext_iff]
    rw [hu]
    refine MeasurableSet.iInter fun z => ?_
    have hv : Measurable (fun y => u y z) :=
      Measurable.ite (measurableSet_lt (ht.sub_const z.val).norm measurable_const)
        measurable_const measurable_const
    exact measurableSet_eq_fun hv measurable_const
  · intro y
    obtain ⟨z,hz,hy⟩ := Set.mem_iUnion₂.mp (hg (hb y))
    rw [Metric.mem_ball,dist_eq_norm] at hy
    have hx : ∃ z, u y z = true := ⟨⟨z,hz⟩,ite_eq_left hy⟩
    rw [show b (u y) = hx.choose.val from dite_eq_left hx]
    apply hδ (t y) (hb y) _ (hS hx.choose.property)
    simpa only [u,ite_eq_left_iff,Bool.false_eq_true,imp_false,not_not] using hx.choose_spec

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
