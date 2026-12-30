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

public import Papers.quantum_learning_and_measurement.StopBridgeObservationChannel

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

/-- Fields of `Decision` for the companion construction: `accept`, `measurable`, `valid`. -/
structure Decision (Ω : Type) [MeasurableSpace Ω] where
  /-- `Decision.accept` has type `Ω → ℝ`. -/
  accept : Ω → ℝ
  /-- `Decision.measurable` has type `Measurable accept`. -/
  measurable : Measurable accept
  /-- `Decision.valid` has type `∀ y, accept y ∈ Set.Icc (0:ℝ) 1`. -/
  valid : ∀ y, accept y ∈ Set.Icc (0:ℝ) 1

namespace Decision
variable (P : Decision Ω)

/-- `weight` is given by `if b then P.accept y else 1 - P.accept y`. -/
def weight (b : Bool) (y : Ω) := if b then P.accept y else 1 - P.accept y

theorem bounded (b : Bool) (y : Ω) : P.weight b y ∈ Set.Icc (0:ℝ) 1 := by
  cases b
  · exact ⟨sub_nonneg.mpr (P.valid y).2,sub_le_self _ (P.valid y).1⟩
  exact P.valid y

theorem observed (b : Bool) : Measurable (P.weight b) := by
  cases b
  · exact measurable_const.sub P.measurable
  exact P.measurable

theorem total (y : Ω) : P.weight true y + P.weight false y = 1 := by
  simp [weight]

end Decision

namespace Record
variable (W : Record Ω D n) (P : Decision Ω)

/-- `coarse` is given by `∫ y, P.weight b y • W.density y ∂W.mass`. -/
def coarse (b : Bool) := ∫ y, P.weight b y • W.density y ∂W.mass

theorem integrable_coarse (b : Bool) :
    Integrable (fun y => P.weight b y • W.density y) W.mass := by
  change Integrable (P.weight b • W.density) W.mass
  exact W.properties.1.bdd_smul (φ:=P.weight b) 1 (P.observed b).aestronglyMeasurable
    (Eventually.of_forall fun y => (Real.norm_of_nonneg (P.bounded b y).1).trans_le
      (P.bounded b y).2)

theorem coarse_positive (b : Bool) : (W.coarse P b).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (integral_nonneg_of_ae (Eventually.of_forall fun y =>
    ((W.properties.2.2.1 y).smul (P.bounded b y).1).nonneg))

theorem total_coarse : ∑ b, W.coarse P b = W.effect Set.univ := by
  rw [Fintype.sum_bool,coarse,coarse,← integral_add (W.integrable_coarse P true)
    (W.integrable_coarse P false),← W.properties.2.2.2 Set.univ MeasurableSet.univ,
    setIntegral_univ]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [← add_smul,P.total,one_smul])

theorem joint (P : Decision Ω) : JointTester (W.coarse P) where
  positive := W.coarse_positive P
  normalized C hc := by rw [W.total_coarse]; exact W.normalized C hc

end Record
end Observations
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
