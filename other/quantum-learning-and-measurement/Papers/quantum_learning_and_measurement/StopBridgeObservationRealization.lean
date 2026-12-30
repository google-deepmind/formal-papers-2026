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

public import Papers.quantum_learning_and_measurement.StopBridgeObservationConsistency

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

open Cuts Cuts.Build
open Cuts.Sequential.Loop
variable {T : Mat D} {A₀ : Mat (D × D) → Prop} {perfect : Bool} {ε η : ℝ}
  {F : Bool → Mat (Slots n D)} {G : Mat (D × D) → ℝ}

/-- `acceptTrue` in the companion construction. -/
def acceptTrue : Decision Bool where
  accept := ({true} : Set Bool).indicator 1
  measurable := measurable_one.indicator (measurableSet_singleton _)
  valid y := by cases y <;> simp

theorem accept_value (P : Measure Bool) :
    (∫ y, acceptTrue.accept y ∂P) = P.real {true} :=
  integral_indicator_one (measurableSet_singleton _)

theorem accept_lift (hf : JointTester F) {J : Mat (D × D)} (hj : Channel J) :
    (∫ y, acceptTrue.accept y ∂(lift hf).assigned J) = rp (F true) (copies n J) := by
  rw [accept_value,singleton_law hf true hj]

/-- `Realizes` is given by `∃ (Ω : Type) (_ : MeasurableSpace Ω) (W : Record Ω D n) (P : Decision
Ω), ∀ J, Channel J → G J = ∫ y, P.accept y ∂W.assigned J`. -/
def Realizes (n : ℕ) (G : Mat (D × D) → ℝ) :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (W : Record Ω D n) (P : Decision Ω),
    ∀ J, Channel J → G J = ∫ y, P.accept y ∂W.assigned J

theorem realizes_iff :
    Realizes n G ↔ ∃ F : Bool → Mat (Slots n D), JointTester F ∧
      ∀ J, Channel J → G J = rp (F true) (copies n J) := by
  constructor
  · rintro ⟨Ω,_,W,P,h⟩
    exact ⟨W.coarse P,W.joint P,fun J hj => (h J hj).trans (W.criterion P hj)⟩
  rintro ⟨F,hf,h⟩
  exact ⟨Bool,inferInstance,lift hf,acceptTrue,fun J hj =>
    (h J hj).trans (accept_lift hf hj).symm⟩

end Observations
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
