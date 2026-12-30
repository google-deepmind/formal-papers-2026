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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordProgram

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}

variable {W : ∀ y, Ω → E → Mat (A y) →ₗ[ℝ] ℝ}

omit [Fintype J] [Fintype Ω] in
theorem Integrated.select [Finite J] [Finite Ω] (h : Integrated D μ C W U) (hc : Density μ C)
    (f : J → E) (hf : ∀ j, f j ∈ D) :
    ∃ (k : ℕ) (b : Fin k → Y) (w : Fin k → ℝ), (∀ i, 0 ≤ w i) ∧
      Complete (fun i => rescale (w i) (C (b i))) ∧
      ∀ j ω, collapse (fun i => rescale (w i) (C (b i)))
        (fun i => W (b i)) ω (f j) = U ω (f j) := by
  let _ := Fintype.ofFinite J
  let _ := Fintype.ofFinite Ω
  let G := Module.finBasis ℝ (Mat α)
  let T := Fin (Module.finrank ℝ (Mat α))
  let q := fun y (u : J × Ω × T) => W y u.2.1 (f u.1) ((C y).push (G u.2.2))
  have hq (u : J × Ω × T) : Integrable (fun y => q y u) μ :=
    (h _ _ (hf _) _).1
  obtain ⟨k,b,w,hw,ht,he⟩ := hc.selected (q := q) hq
  refine ⟨k,b,w,hw,ht,fun j ω => G.ext fun i => ?_⟩
  rw [collapse,LinearMap.sum_apply,← (h ω _ (hf j) (G i)).2]
  refine Eq.trans ?_ (he (j,ω,i))
  refine Finset.sum_congr rfl (fun z _ => ?_)
  change W (b z) ω (f j) ((rescale (w z) (C (b z))).push (G i)) = _
  rw [rescale_push (hw z),map_smul]
  rfl

omit [DecidableEq α] [Fintype Ω] [Fintype J] in
lemma collapse_agree {A : ι → Type} (C : ∀ i, Operation α (A i))
    {W T : ∀ i, Ω → E → Mat (A i) →ₗ[ℝ] ℝ} (e : E)
    (h : ∀ i ω, W i ω e = T i ω e) (ω : Ω) :
    collapse C W ω e = collapse C T ω e := by
  unfold collapse
  simp only [h]

omit [Fintype J] in
theorem integrated_reduce [Finite J] (h : Integrated D μ C W U) (hc : Density μ C)
    (f : J → E) (hf : ∀ j, f j ∈ D)
    (ih : ∀ y, ∃ T, FiniteProgram B S T ∧ ∀ j ω, T ω (f j) = W y ω (f j)) :
    ∃ T, FiniteProgram B S T ∧ ∀ j ω, T ω (f j) = U ω (f j) := by
  let _ := Fintype.ofFinite J
  obtain ⟨k,b,w,_,ht,he⟩ := h.select hc f hf
  choose T hT hW using fun i => ih (b i)
  refine ⟨_,FiniteProgram.process ht hT,fun j ω => ?_⟩
  exact (collapse_agree _ (f j) (fun i => hW i j) ω).trans (he j ω)

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
