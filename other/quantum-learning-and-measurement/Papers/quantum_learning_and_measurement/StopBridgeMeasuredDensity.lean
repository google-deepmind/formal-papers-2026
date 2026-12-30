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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredWeight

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
open Phase.Certification.Integrated.Cuts.Sequential
variable [DecidableEq α] [DecidableEq β]
namespace RawReport
open Phase.Certification.Integrated.Cuts
open Phase.Certification.Integrated.Cuts.Operation
open Sector.Counted
variable [Countable ι] {Λ : ι → Type} [∀ i, MeasurableSpace (Λ i)]
  {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {M : ∀ i, Sector (Λ i) β (A i)} {H : Mat β}
open QuantumLearning.CombFactor (traceOut foldTrace)
open scoped ENNReal
variable {p : ∀ i, Λ i → Prop} (h : Weight M H) (hg : ∀ i, ∀ᵐ x ∂(M i).mass, p i x)
omit [Countable ι] [∀ i, DecidableEq (A i)] [DecidableEq β] in
/-- `sourceMap` is given by `⟨A x.1 × β,inferInstance,maps M x⟩`. -/
def sourceMap (M : ∀ i, Sector (Λ i) β (A i)) (x : Σ i, Λ i) :
    Operation β (A x.1) := ⟨A x.1 × β,inferInstance,maps M x⟩

omit [Countable ι] in
theorem pull (M : ∀ i, Sector (Λ i) β (A i)) (x : Σ i, Λ i) :
    (sourceMap M x).pull 1 = effect (maps M x) := by
  simp only [Operation.pull,sourceMap,Matrix.mul_one]
  rfl

/-- `lift` in the companion construction. -/
def lift (h : Weight M H) (hg : ∀ i, ∀ᵐ x ∂(M i).mass, p i x) : Report β where
  events := ⟨Σ i, Λ i,inferInstance,reference M,h.finite,
    {y | p y.1 y.2}, full (p := fun y => p y.1 y.2) hg⟩
  system y := ⟨A y.1,inferInstance,inferInstance⟩
  map := sourceMap M
  integrable := by
    change Integrable (fun y => (sourceMap M y).pull 1) (reference M)
    simp_rw [pull]
    exact h.integrable

theorem effect_lift : (lift h hg).effect = H := by
  change (∫ y, (sourceMap M y).pull 1 ∂reference M) = H
  simp_rw [pull]
  exact h.total

theorem recover (Z : Mat β) (i : ι) {s : Set (Λ i)} (hs : MeasurableSet s) :
    (∫ x in s, (lift h hg).output (fun _ : Unit => Z) ⟨i,x⟩ () ∂(M i).mass) =
      forward Z ((M i).op s) :=
  (M i).output_event hs Z

end RawReport
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
