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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredDecode

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
variable [DecidableEq α] [DecidableEq β] [MeasurableSpace ι] {μ : Measure ι} [IsFiniteMeasure μ]
  {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {C : ∀ i, Operation β (A i)} {good : ι → Prop} {G : ι → Ω → E → ℝ}
namespace Packet
omit [DecidableEq α] [IsFiniteMeasure μ] in
theorem envelope (hf : Integrable (fun i => (C i).pull 1) μ)
    (hg : ∀ᵐ i ∂μ, good i) (hm : ∀ y x, AEStronglyMeasurable (fun i => G i y x) μ)
    (hx : ∀ x, (X x).PosSemidef)
    (h : ∀ i, good i → Distribution (fun x => X x ⊗ₖ (C i).push (Y x)) (G i)) (y : Ω) (x : E) :
    Integrable (fun i => G i y x) μ := by
  have hi := ((pairMap (Y x)).toContinuousLinearMap.integrable_comp hf).const_mul (X x).trace.re
  refine hi.mono' (hm y x) ?_
  filter_upwards [hg] with i hi
  refine ((h i hi).dom y x).trans_eq ?_
  change (X x ⊗ₖ (C i).push (Y x)).trace.re = (X x).trace.re * rp (Y x) ((C i).pull 1)
  rw [trace_kronecker,Complex.mul_re,← (Complex.nonneg_iff.mp (hx x).trace_nonneg).2,
    zero_mul,sub_zero,rp_comm,rp,← (C i).trace_push]

theorem compress {R : Family Ω E} (hc : Closed R) (hr : Scalable R)
    (hf : Integrable (fun i => (C i).pull 1) μ)
    (hg : ∀ᵐ i ∂μ, good i) (hm : ∀ y x, AEStronglyMeasurable (fun i => G i y x) μ)
    (hx : ∀ x, (X x).PosSemidef) (hw : W.FG) (hs : ∀ i, good i → ∀ y, G i y ∈ W)
    (h : ∀ i, good i → Distribution (fun x => X x ⊗ₖ (C i).push (Y x)) (G i))
    (hr' : ∀ i, good i → R (fun x => X x ⊗ₖ (C i).push (Y x)) (G i)) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (D : Operation β B),
      D.pull 1 = (∫ i, (C i).pull 1 ∂μ) ∧
      R (fun x => X x ⊗ₖ D.push (Y x)) (Aggregate μ G) := by
  classical
  obtain ⟨I,_,b,w,hb,hp,he,ht⟩ := sample_policy hf hg (envelope hf hg hm hx h) hw hs
  let D := fun i => rescale (w i) (C (b i))
  refine ⟨_,inferInstance,inferInstance,pack D,?_,?_⟩
  · rw [effect]
    simp only [D,rescale_pull (hp _).le,he]
  · rw [← ht]
    refine release hc fun i => ?_
    simp only [D,rescale_push (hp i).le,kronecker_smul]
    exact hr (hr' (b i) (hb i)) _ (hp i)

end Packet
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
