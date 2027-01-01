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

public import Papers.quantum_learning_and_measurement.StopBridgeObservationMeasure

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

namespace Record
variable (W : Record Ω D n) {t₀ : Set Ω}

/-- `density` is given by `W.exists_density.choose`. -/
def density := W.exists_density.choose

theorem properties : Integrable W.density W.mass ∧ StronglyMeasurable W.density ∧
    (∀ x, (W.density x).PosSemidef) ∧
    ∀ t, MeasurableSet t → (∫ x in t, W.density x ∂W.mass) = W.effect t :=
  W.exists_density.choose_spec

theorem tester : Tester W.mass W.density := by
  refine ⟨⟨W.properties.1,Eventually.of_forall W.properties.2.2.1⟩,?_⟩
  have he := W.properties.2.2.2 Set.univ MeasurableSet.univ
  rw [setIntegral_univ] at he
  rw [he]
  exact W.normalized

/-- `distribution` is given by `W.mass.withDensity (fun y => ENNReal.ofReal (probability n U
(W.density y)))`. -/
def distribution (U : Mat D) :=
  W.mass.withDensity (fun y => ENNReal.ofReal (probability n U (W.density y)))

theorem distribution_apply (U : Mat D) (ht : MeasurableSet t₀) :
    W.distribution U t₀ = ENNReal.ofReal (rp (W.effect t₀) (copies n (choiOp U))) := by
  rw [distribution,withDensity_apply _ ht,← probability_eq,
    ← ofReal_integral_eq_lintegral_ofReal (W.tester.effects.integrable U).integrableOn
      (Eventually.of_forall fun _ => Observations.positive (W.properties.2.2.1 _) U),
    (probability n U).integral_comp_comm W.properties.1.integrableOn,W.properties.2.2.2 t₀ ht]

theorem certain (hu : Uᴴ * U = 1) : IsProbabilityMeasure (W.distribution U) := by
  constructor
  rw [W.distribution_apply U MeasurableSet.univ,← probability_eq,
    anchor (M:=W.effect Set.univ) ⟨W.positive _ MeasurableSet.univ,W.normalized⟩ hu,
    ENNReal.ofReal_one]

theorem derivative (U : Mat D) :
    (fun y => ((W.distribution U).rnDeriv W.mass y).toReal) =ᵐ[W.mass]
      fun y => probability n U (W.density y) := by
  have he := Measure.rnDeriv_withDensity₀ W.mass
    (W.tester.effects.integrable U).aemeasurable.ennreal_ofReal
  exact he.mono fun _ h => (congrArg ENNReal.toReal h).trans
    (ENNReal.toReal_ofReal (Observations.positive (W.properties.2.2.1 _) U))

end Record
end Observations
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
