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

public import Papers.quantum_learning_and_measurement.ResetBridgePredictReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.CalibrationDecisions
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open QuantumLearning.Block.Lower
variable {G : Type} [Fintype G] [DecidableEq G]
  {r : Mat A → ℝ} {δ η : ℝ}
  {B : Procedures (Mat A)} {Y' : Mat A → Mat G} {H : Ω → Mat A}
open MeasureTheory
variable {T : Type*} [MeasurableSpace T] {μ ν : Measure T}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : T → ℝ} {a b : ℝ}

/-- `levels` is given by `{x | t ∈ Set.Ioc a (f x)}`. -/
def levels (f : T → ℝ) (a t : ℝ) := {x | t ∈ Set.Ioc a (f x)}

lemma levels_measurable (hf : Measurable f) (a t : ℝ) : MeasurableSet (levels f a t) :=
  (measurableSet_lt (measurable_const (a := a)) (measurable_const (a := t))).inter
    (measurableSet_le measurable_const hf)

lemma layering (hf : Measurable f) (hb : ∀ x, f x ∈ Set.Icc a b) (μ : Measure T)
    [IsProbabilityMeasure μ] :
    IntegrableOn (fun t => μ.real (levels f a t)) (Set.Ioc a b) ∧
    (∫ x, f x ∂μ) - a = ∫ t in Set.Ioc a b, μ.real (levels f a t) := by
  let Y : T → ℝ → ℝ := fun x => (Set.Ioc a (f x)).indicator 1
  let κ := volume.restrict (Set.Ioc a b)
  have hi : Integrable (Function.uncurry Y) (μ.prod κ) := by
    let _ : IsFiniteMeasure κ := isFiniteMeasure_restrict.mpr (by finiteness)
    let U := {z : T × ℝ | z.2 ∈ Set.Ioc a (f z.1)}
    have hu : MeasurableSet U :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hf.comp measurable_fst))
    exact (integrable_const (1:ℝ)).indicator hu
  have hs (x : T) : (∫ t, Y x t ∂κ) = f x - a := by
    rw [show Y x = (Set.Ioc a (f x)).indicator (1 : ℝ → ℝ) from rfl,
      integral_indicator_one measurableSet_Ioc]
    unfold κ
    rw [measureReal_restrict_apply measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc_right (hb x).2),Real.volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr (hb x).1)]
  have hr (t : ℝ) : (∫ x, Y x t ∂μ) = μ.real (levels f a t) :=
    integral_indicator_one (levels_measurable hf a t)
  have ht : Integrable (fun t => ∫ x, Y x t ∂μ) κ := hi.integral_prod_right
  simp_rw [hr] at ht
  have hl : Integrable (fun x => ∫ t, Y x t ∂κ) μ := hi.integral_prod_left
  simp_rw [hs] at hl
  have hh := integral_integral_swap (f := Y) hi
  simp_rw [hs,hr] at hh
  have hu : Integrable f μ := by
    have hx := hl.add (integrable_const a)
    convert hx using 1
    funext x
    simp
  rw [integral_sub hu (integrable_const a),integral_const] at hh
  exact ⟨ht,by simpa [κ] using hh⟩

end QuantumLearning.Reset.CalibrationDecisions

end

end Papers.quantum_learning_and_measurement
