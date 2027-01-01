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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordPatch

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
open Precision Fit

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Z : Mat n}
variable {L : Set (List ℕ)} {l : List ℕ} {Q : Ω → Mat n → ℝ}
variable {N R m k : ℕ} {ε ξ w : ℝ}
open Compete

variable {G : Batch n k → Y → ℝ} {c : Y → ℕ} {H : Mat n → ℝ}
open scoped ENNReal

variable {T : Type} [MeasurableSpace T] {p : Mat n → Measure T} {d : T → Model V}

omit [IsProbabilityMeasure μ] in
theorem bind_real {g : Y → ℝ} (hg : ∀ y, 0 ≤ g y) (hi : Integrable g μ)
    (K : ProbabilityTheory.Kernel Y T) (hk : ∀ y, IsProbabilityMeasure (K y))
    {s : Set T} (hs : MeasurableSet s) :
    Integrable (fun y => g y * (K y).real s) μ ∧
    (∫ y, g y * (K y).real s ∂μ) =
      ((μ.withDensity (fun y => ENNReal.ofReal (g y))).bind K).real s := by
  have hm : Measurable (fun y => (K y).real s) := (K.measurable_coe hs).ennreal_toReal
  have hu : ∀ᵐ y ∂μ, ‖(K y).real s‖ ≤ 1 := by
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have ht := hi.mul_bdd hm.aestronglyMeasurable hu
  refine ⟨ht,?_⟩
  rw [measureReal_def,Measure.bind_apply hs K.measurable.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (K.measurable_coe hs).aemeasurable]
  have hn : 0 ≤ᵐ[μ] fun y => g y * (K y).real s :=
    Filter.Eventually.of_forall fun y => mul_nonneg (hg y) measureReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae hn ht.aestronglyMeasurable]
  congr 1
  apply lintegral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change ENNReal.ofReal (g y * (K y).real s) = ENNReal.ofReal (g y) * K y s
    rw [ENNReal.ofReal_mul (hg y),measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- `observePacket` is given by `μ.withDensity (fun y => ENNReal.ofReal (G (same k X) y))`. -/
def observePacket (μ : Measure Y) (G : Batch n k → Y → ℝ) (X : Mat n) :=
  μ.withDensity (fun y => ENNReal.ofReal (G (same k X) y))

omit [Nonempty n] [Fintype n] [IsProbabilityMeasure μ] in
theorem Kernel.prob (h : Kernel V μ G c) (hx : proc V X) :
    IsProbabilityMeasure (observePacket μ G X) := by
  obtain ⟨hg,hi,ht⟩ := h.law (same k X) (fun _ => hx)
  rw [isProbabilityMeasure_iff,observePacket,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ,← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hg),
    ht, ENNReal.ofReal_one]

omit [Nonempty n] [Fintype n] in
theorem Kernel.learner (h : Kernel V μ G c) (hk : k ≤ R) (hc : ∀ y, c y ≤ N)
    (K : Mat n → ProbabilityTheory.Kernel Y T)
    (hn : ∀ y, Learner V R T (N - c y) (fun X => K X y)) :
    Learner V R T N (fun X => (observePacket μ G X).bind (K X)) := by
  refine .record hk h hc ?_ hn
  intro X hx _ hs
  obtain ⟨hg,hi,_⟩ := h.law (same k X) (fun _ => hx)
  exact bind_real hg hi (K X) (fun y => (hn y).prob hx) hs

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
