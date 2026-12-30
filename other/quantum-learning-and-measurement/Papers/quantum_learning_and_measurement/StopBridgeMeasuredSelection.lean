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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredTensor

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
variable [DecidableEq α] [MeasurableSpace ι] {μ : Measure ι} [IsFiniteMeasure μ]
  {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {C : ∀ i, Operation α (A i)} {good : ι → Prop} {G : ι → Ω → E → ℝ}
/-- `Aggregate` is given by `∫ i, G i y x ∂μ`. -/
def Aggregate (μ : Measure ι) (G : ι → Ω → E → ℝ) (y : Ω) (x : E) :=
  ∫ i, G i y x ∂μ

/-- Fields of `Normalized` for the companion construction: `integrable`, `total`. -/
structure Normalized (μ : Measure ι) (C : ∀ i, Operation α (A i)) : Prop where
  /-- `Normalized.integrable` has type `Integrable (fun i => (C i).pull 1) μ`. -/
  integrable : Integrable (fun i => (C i).pull 1) μ
  /-- `Normalized.total` has type `∫ i, (C i).pull 1 ∂μ = 1`. -/
  total : ∫ i, (C i).pull 1 ∂μ = 1

omit [Fintype α] [DecidableEq α] in
omit [Fintype Ω] in
theorem sample_policy [Finite Ω] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {F : ι → V} (hf : Integrable F μ)
    (hg : ∀ᵐ i ∂μ, good i) (hi : ∀ y x, Integrable (fun i => G i y x) μ)
    (hw : W.FG) (hs : ∀ i, good i → ∀ y, G i y ∈ W) :
    ∃ (I : Type) (_ : Fintype I) (b : I → ι) (w : I → ℝ), (∀ i, good (b i)) ∧
      (∀ i, 0 < w i) ∧ (∑ i, w i • F (b i)) = (∫ i, F i ∂μ) ∧
      marginal (fun i y x => w i * G (b i) y x) = Aggregate μ G := by
  let _ := Fintype.ofFinite Ω
  classical
  let H : ι → Ω → E → ℝ := fun i => if good i then G i else 0
  have hh (i) (y) : H i y ∈ W := by
    by_cases h : good i
    · simpa only [H,ite_eq_left h] using hs i h y
    simp only [H,ite_eq_right h,Pi.zero_apply,Submodule.zero_mem]
  have he (y) (x) : (fun i => G i y x) =ᵐ[μ] fun i => H i y x := by
    filter_upwards [hg] with i h
    simp only [H,ite_eq_left h]
  obtain ⟨I,_,b,w,hb,hw',hf',ht⟩ := positive_sample hg hf
    (fun t : Ω × E => (hi t.1 t.2).congr (he _ _)) (transpose_small hw hh)
  refine ⟨I,_,b,w,hb,hw',hf',?_⟩
  funext y x
  rw [Aggregate,integral_congr_ae (he y x)]
  simpa only [H,ite_eq_left (hb _),smul_eq_mul,marginal] using ht (y,x)

end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
