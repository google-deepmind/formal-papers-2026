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

public import Papers.quantum_learning_and_measurement.StopBridgeObservationSensitivity

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}



open QuantumLearning.Reset.Reuse

namespace Observations
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {r₀ : ℕ} {M : Mat (Slots n D)} {E : Ω → Mat (Slots n D)}
  {V U : Mat D} {J : Mat (Slots n D)}

/-- Fields of `Record` for the companion construction: `effect`, `positive`, `normalized`. -/
structure Record (Ω : Type) [MeasurableSpace Ω] (D : Type) [Fintype D] [DecidableEq D]
    (n : ℕ) where
  /-- `Record.effect` has type `VectorMeasure Ω (Mat (Slots n D))`. -/
  effect : VectorMeasure Ω (Mat (Slots n D))
  /-- `Record.positive` has type `∀ t, MeasurableSet t → (effect t).PosSemidef`. -/
  positive : ∀ t, MeasurableSet t → (effect t).PosSemidef
  /-- `Record.normalized` in the companion construction. -/
  normalized : ∀ C : Fin n → Mat (D × D), (∀ i, Channel (C i)) →
    (effect Set.univ * tensor C).trace = 1


namespace Record
variable (W : Record Ω D n) {t₀ : Set Ω}

/-- `size` is given by `Complex.reCLM.comp (Matrix.traceLinearMap (Slots n D) ℝ
ℂ).toContinuousLinearMap`. -/
def size : Mat (Slots n D) →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap (Slots n D) ℝ ℂ).toContinuousLinearMap

theorem size_pos (ht : MeasurableSet t₀) : 0 ≤ size (W.effect t₀) :=
  (Complex.nonneg_iff.mp (W.positive _ ht).trace_nonneg).1

/-- `mass` in the companion construction. -/
def mass : Measure Ω := Measure.ofMeasurable
  (fun t _ => ENNReal.ofReal (size (W.effect t)))
  (by rw [W.effect.empty,map_zero,ENNReal.ofReal_zero])
  (by
    intro f hm hd
    have h := (W.effect.m_iUnion hm hd).mapL size
    rw [← h.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun i => W.size_pos (hm i)) h.summable])

theorem mass_apply (ht : MeasurableSet t₀) :
    W.mass t₀ = ENNReal.ofReal (size (W.effect t₀)) := Measure.ofMeasurable_apply _ ht

instance : IsFiniteMeasure W.mass :=
  ⟨by rw [W.mass_apply MeasurableSet.univ];exact ENNReal.ofReal_lt_top⟩

theorem absolute (t : Set Ω) (ht : MeasurableSet t) (hz : W.mass t = 0) :
    W.effect t = 0 := by
  rw [W.mass_apply ht,ENNReal.ofReal_eq_zero] at hz
  exact (W.positive t ht).trace_eq_zero_iff.mp
    (Complex.ext (le_antisymm hz (W.size_pos ht))
      (Complex.nonneg_iff.mp (W.positive t ht).trace_nonneg).2.symm)

theorem exists_density :
    ∃ F : Ω → Mat (Slots n D), Integrable F W.mass ∧ StronglyMeasurable F ∧
      (∀ x, (F x).PosSemidef) ∧
      ∀ t, MeasurableSet t → (∫ x in t, F x ∂W.mass) = W.effect t :=
  Records.positive_matrix_density W.effect W.absolute W.positive

end Record
end Observations
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
