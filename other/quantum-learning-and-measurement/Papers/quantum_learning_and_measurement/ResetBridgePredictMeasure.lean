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

public import Papers.quantum_learning_and_measurement.ResetBridgePredictLayer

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

theorem loss_of_events (he : ∀ U, MeasurableSet U → |ν.real U - μ.real U| ≤ ε)
    (hf : Measurable f) (hab : a ≤ b) (hb : ∀ x, f x ∈ Set.Icc a b) :
    |(∫ x, f x ∂ν) - ∫ x, f x ∂μ| ≤ (b-a)*ε := by
  obtain ⟨hn,hν⟩ := layering hf hb ν
  obtain ⟨hm,hμ⟩ := layering hf hb μ
  have ht := norm_setIntegral_le_of_norm_le_const
    (f := fun t => ν.real (levels f a t) - μ.real (levels f a t))
    (μ := volume) (s := Set.Ioc a b) (C := ε) (by finiteness)
    (fun t _ => by rw [Real.norm_eq_abs];exact he _ (levels_measurable hf a t))
  rwa [Real.norm_eq_abs,integral_sub hn hm,← hν,← hμ,sub_sub_sub_cancel_right,
    Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab),mul_comm ε] at ht

/-- `Observable` is given by `(∀ X, proc V X → IsProbabilityMeasure (U X)) ∧ ∀ s, MeasurableSet s
→ ∃ r, Event B r ∧ ∀ X, proc V X → r X = (U X).real s`. -/
def Observable (V : Submodule ℝ (Mat A)) (B : Procedures (Mat A))
    (U : Mat A → Measure T) : Prop :=
  (∀ X, proc V X → IsProbabilityMeasure (U X)) ∧
  ∀ s, MeasurableSet s → ∃ r, Event B r ∧ ∀ X, proc V X → r X = (U X).real s

omit [Fintype A] [Nonempty A] in
theorem Accuracy.measurable_event (h : Accuracy B X Y ε)
    {U : Mat A → Measure T} (hu : Observable V B U)
    (hx : proc V X) (hy : proc V Y) (s : Set T) (hs : MeasurableSet s) :
    |(U Y).real s - (U X).real s| ≤ ε := by
  obtain ⟨r,hr,he⟩ := hu.2 s hs
  rw [← he _ hy,← he _ hx]
  exact h _ hr

omit [Fintype A] [Nonempty A] in
theorem Accuracy.risk (h : Accuracy B X Y ε)
    {U : Mat A → Measure T} (hu : Observable V B U)
    (hx : proc V X) (hy : proc V Y)
    (hf : Measurable f) (hab : a ≤ b) (hb : ∀ x, f x ∈ Set.Icc a b) :
    |(∫ x, f x ∂U Y) - ∫ x, f x ∂U X| ≤ (b-a)*ε := by
  let _ := hu.1 X hx
  let _ := hu.1 Y hy
  exact loss_of_events (h.measurable_event hu hx hy) hf hab hb

end QuantumLearning.Reset.CalibrationDecisions

end

end Papers.quantum_learning_and_measurement
