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

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Papers.quantum_learning_and_measurement.LearnBridgeChoiMeasure

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Strongly measurable positive representatives and their square roots
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
open Readout Volterra
namespace Feedback

open Filter TopologicalSpace
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {s : Set Y}
  [CompleteSpace H] [FiniteDimensional ℂ H]
  {D : Y → Op H}

theorem measurable_positive [SigmaFinite ν] (Q : VectorMeasure Y (Op H))
    (h : ∀ s, MeasurableSet s → ν s = 0 → Q s = 0)
    (hp : ∀ s, MeasurableSet s → 0 ≤ Q s) :
    ∃ D : Y → Op H, Integrable D ν ∧ StronglyMeasurable D ∧ (∀ y, 0 ≤ D y) ∧
      ∀ s, MeasurableSet s → (∫ y in s, D y ∂ν) = Q s := by
  classical
  obtain ⟨D,hd,hh,he⟩ := positive_radon Q h hp
  let f := hd.1.mk D
  let B := {y | D y ≠ f y}
  let N := toMeasurable ν B
  have hm : MeasurableSet N := measurableSet_toMeasurable ν B
  have hz : ν N = 0 := (measure_toMeasurable (μ := ν) B).trans hd.1.ae_eq_mk
  let g (y : Y) := if y ∈ N then 0 else f y
  have hg {y} (hy : y ∉ N) : g y = D y := by
    rw [show g y = f y from ite_eq_right hy]
    exact (not_ne_iff.mp fun h' => hy (subset_toMeasurable ν B h')).symm
  have hae : g =ᵐ[ν] D := (ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hz) : ∀ᵐ y
      ∂ν, y ∉ N).mono fun _ hy => hg hy
  refine ⟨g,hd.congr hae.symm,StronglyMeasurable.ite hm stronglyMeasurable_const
    hd.1.stronglyMeasurable_mk,fun y => ?_,fun s hs => ?_⟩
  · by_cases hy : y ∈ N
    · simp [g,hy]
    rw [hg hy]
    exact hh y
  exact (setIntegral_congr_ae hs (hae.mono fun _ hy _ => hy)).trans (he s hs)

theorem strong_within {V W : Type*} [TopologicalSpace V] [PseudoMetrizableSpace V]
    [SecondCountableTopology V] [TopologicalSpace W] {g : V → W} {S : Set V} {f : Y → V}
    (hc : ContinuousOn g S) (hm : StronglyMeasurable f) (h : ∀ y, f y ∈ S) :
    StronglyMeasurable (fun y => g (f y)) := by
  let : MeasurableSpace V := borel _
  let : BorelSpace V := ⟨rfl⟩
  let L (y : Y) : S := ⟨f y,h y⟩
  have he : Measurable L := hm.measurable.subtype_mk
  have hg := continuousOn_iff_continuous_domRestrict.mp hc
  exact hg.comp_stronglyMeasurable he.stronglyMeasurable

theorem sqrt_strong (hd : StronglyMeasurable D) (hp : ∀ y, 0 ≤ D y) :
    StronglyMeasurable (fun y => CFC.sqrt (D y)) :=
  strong_within CFC.continuousOn_sqrt hd hp


end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
