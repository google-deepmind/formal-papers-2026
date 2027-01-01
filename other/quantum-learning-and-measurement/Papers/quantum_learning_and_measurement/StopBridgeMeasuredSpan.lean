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

public import Papers.quantum_learning_and_measurement.StopBridgeOptimal
public import Papers.quantum_learning_and_measurement.StopBridgeAllSamples
public import Papers.quantum_learning_and_measurement.ResetBridgeRecordRescale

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
variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- Linear functionals restricted to the image of an experiment. -/
def restrict (Z : E → V) : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun L := fun x => L (Z x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `coordinates` is given by `LinearMap.range (restrict Z)`. -/
def coordinates (Z : E → V) := LinearMap.range (restrict Z)

theorem coordinates_fg [FiniteDimensional ℝ V] (Z : E → V) : (coordinates Z).FG :=
  Module.Finite.iff_fg.mp (Module.Finite.range _)

/-- `Contains` is given by `∀ L : V →ₗ[ℝ] ℝ, (fun x => L (Z x)) ∈ W`. -/
def Contains (W : Submodule ℝ (E → ℝ)) (Z : E → V) :=
  ∀ L : V →ₗ[ℝ] ℝ, (fun x => L (Z x)) ∈ W

theorem contains (Z : E → V) : Contains (coordinates Z) Z := fun L => ⟨L,rfl⟩

omit [Fintype β] in
theorem Contains.push (hx : Contains W X) (C : Operation α β) :
    Contains W (C.push ∘ X) :=
  fun L => hx (L.comp C.map)

omit [Fintype Ω] in
theorem transpose_small [Finite Ω] {G : ι → Ω → E → ℝ} (hw : W.FG) (h : ∀ i y, G i y ∈ W) :
    Small (fun t : Ω × E => fun i => G i t.1 t.2) := by
  let _ := Fintype.ofFinite Ω
  let _ := Module.Finite.of_fg hw
  let Z : ι → Ω → W := fun i y => ⟨G i y,h i y⟩
  refine (coordinates_fg Z).of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨y,x⟩,rfl⟩
  let L : W →ₗ[ℝ] ℝ := (LinearMap.proj x).comp W.subtype
  exact ⟨L.comp (LinearMap.proj y),rfl⟩

end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
