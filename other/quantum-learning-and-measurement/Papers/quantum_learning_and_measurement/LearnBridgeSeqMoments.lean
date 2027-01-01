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

public import Papers.quantum_learning_and_measurement.LearnBridgeWeakDiagonal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A universal subsequence for all microscopic moments
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Subsequence
open Calibration.Subsequence Mesh

universe u
variable {T a : ℝ} {p q : ℕ} {X : Type*} {M : X → Device.{u} a} {z : ℕ → X}

open scoped Classical in
/-- Abbreviation for `Σ q p : ℕ, Letters q × Letters p`. -/
abbrev Index := Σ q p : ℕ, Letters q × Letters p

open scoped Classical in
/-- Abbreviation for `Times i.1 × Times i.2.1`. -/
abbrev Domain (i : Index) := Times i.1 × Times i.2.1

open scoped Classical in
/-- `measure` is given by `volume.restrict (simplex T i.1 ×ˢ simplex T i.2.1)`. -/
def measure (T : ℝ) (i : Index) : Measure (Domain i) :=
  volume.restrict (simplex T i.1 ×ˢ simplex T i.2.1)

open scoped Classical in
/-- `Moments` is given by `∀ q p : ℕ, ∀ K : Letters q, ∀ J : Letters p, Stable (volume.restrict
(simplex T q ×ˢ simplex T p)) (fun n => (M (z n)).bath.moment K J)`. -/
def Moments (T : ℝ) (M : X → Device.{u} a) (z : ℕ → X) :=
  ∀ q p : ℕ, ∀ K : Letters q, ∀ J : Letters p,
    Stable (volume.restrict (simplex T q ×ˢ simplex T p))
      (fun n => (M (z n)).bath.moment K J)

open scoped Classical in
theorem extract (T : ℝ) (ha : 0 < a) (M : X → Device.{u} a) (z : ℕ → X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Moments T M (z ∘ φ) := by
  let F := fun (i : Index) (n : ℕ) =>
    (M (z n)).bath.moment i.2.2.1 i.2.2.2
  let c : Index → ℝ := fun i => a^(i.1+i.2.1)
  have hc (i : Index) : 0 ≤ c i := pow_nonneg ha.le _
  have hf (i : Index) (n : ℕ) : Measurable (F i n) :=
    (M (z n)).bath.moment_measurable _ _ ha
  have hb (i : Index) (n : ℕ) (x : Domain i) : ‖F i n x‖ ≤ c i :=
    (M (z n)).bath.moment_norm _ _ ha.le _
  have second (i : Index) : SecondCountableTopology (Lp ℂ 1 (measure T i)) := by
    have : IsFiniteMeasure (measure T i) :=
      ⟨by rw [measure,Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (double_finite _ _
          _)⟩
    have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
    have : MeasurableSpace.CountablyGenerated (Domain i) := BorelSpace.countablyGenerated
    have : SFinite (measure T i) := inferInstance
    have : IsSeparable (measure T i) := by infer_instance
    exact Lp.SecondCountableTopology
  obtain ⟨φ,hφ,h⟩ := diagonal (Y := Domain) (measure T) F hc hf hb
  exact ⟨φ,hφ,fun q p K J => h ⟨q,p,K,J⟩⟩


end Subsequence
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
