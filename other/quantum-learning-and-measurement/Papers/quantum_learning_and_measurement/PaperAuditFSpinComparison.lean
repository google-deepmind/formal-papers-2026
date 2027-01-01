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

public import Papers.quantum_learning_and_measurement.PaperAuditFSpinParity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Consequences of the parity tests for continuous calibration

Use the actual Pauli laboratory with arbitrary finite accessible quantum
dimension and intervention count per protocol. A parity setting uses
dimension two, yet separates every pair that can be distinguished.
-/

open Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.Control.Spin.Actual.Parity

open Calibration

universe u
variable {a T : ℝ} {Z : Type*} {U V : Device.{u} a}

/-- `tests` is given by `⟨read P (M x), bounds P _⟩`. -/
def tests (T : ℝ) (M : Z → Device.{u} a) (P : Test T) (x : Z) : Set.Icc (0:ℝ) 1 :=
  ⟨read P (M x), bounds P _⟩

theorem contraction (ha : 0 < a) (hT : 0 ≤ T) (M : Z → Device.{u} a) :
    Contractive (tests T M) (distance T M) := by
  intro P x y
  obtain ⟨μ,h,he⟩ := (physical M P).actual
  change |read P (M x) - read P (M y)| ≤ distance T M x y
  rw [← he,← he]
  exact h.bound x y (measurableSet_singleton true) ha hT

/-- The tolerance is uniform in the class and the two environment spaces. -/
theorem inverse (ha : 0 < a) (hT : 0 < T) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ (M : Z → Device.{u} a) (x y : Z),
      (∀ P : Test T, |read P (M x) - read P (M y)| ≤ δ) →
      distance T M x y ≤ Real.exp (-(1/16) * Real.sqrt
        (Real.log (Real.exp 1 / δ) * Real.log (Real.log (Real.exp 1 / δ)))) := by
  filter_upwards [Policy.metric_inverse.{u} ha hT,self_mem_nhdsWithin] with δ h hδ
  intro M x y hb
  exact (upper x y ha hT.le M).trans (h _ _ (dominates _ _ (le_of_lt hδ) hb)).2

/-- A fixed pulse schedule with a parity readout distinguishes any
pair with positive full operational distance. -/
theorem separates (ha : 0 < a) (hT : 0 < T) (M : Z → Device.{u} a) (x y : Z) :
    0 < distance T M x y ↔ ∃ P : Test T, read P (M x) ≠ read P (M y) := by
  constructor
  · intro hd
    by_contra! h
    have hb := dominates (T := T) (M x) (M y) le_rfl (fun P => by simp [h P])
    have hz := (Policy.metric_zero ha hT).mpr
      (le_antisymm hb (oneBit_nonneg _ _ _))
    exact hd.not_ge ((upper x y ha hT.le M).trans_eq hz)
  rintro ⟨P,h⟩
  exact (abs_pos.mpr (sub_ne_zero.mpr h)).trans_le (contraction ha hT.le M P x y)

theorem resolves (ha : 0 < a) (hT : 0 < T) (M : Z → Device.{u} a) :
    Resolves (tests T M) (distance T M) := by
  intro ε he
  obtain ⟨δ,h,hle,hδ⟩ := ((inverse (Z := Z) ha hT).and
    ((modulus_limit.eventually (gt_mem_nhds he)).and self_mem_nhdsWithin)).exists
  exact ⟨δ,hδ,fun x y hh => (h M x y hh).trans (le_of_lt hle)⟩

/-- Uniform calibration is possible exactly when a preassigned finite
list of fixed parity experiments suffices, with independent repetitions. -/
theorem fixed_calibration [Nonempty Z] (ha : 0 < a) (hT : 0 < T) (M : Z → Device.{u} a) :
    UniformCalibration (experiments T M) (fun x y => distance T id (M x) (M y)) ↔
      Calibrates (tests T M) (fun x y => distance T id (M x) (M y)) := by
  have : Nonempty (Test T) := ⟨.finish hT.le,true⟩
  have hc := contraction ha hT.le (id (α := Device.{u} a))
  have hr := resolves ha hT (id (α := Device.{u} a))
  refine (continuous ha hT M).1.trans (calibration_iff (fun P x y => hc P (M x) (M y)) ?_).symm
  intro ε he
  obtain ⟨δ,hδ,h⟩ := hr ε he
  exact ⟨δ,hδ,fun x y => h (M x) (M y)⟩


end QuantumLearning.Control.Spin.Actual.Parity
end

end Papers.quantum_learning_and_measurement
