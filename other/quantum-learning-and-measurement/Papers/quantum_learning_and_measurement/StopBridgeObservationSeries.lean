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

public import Papers.quantum_learning_and_measurement.StopBridgeObservationSummable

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

variable {Z : Type} {F : Z → Mat (Slots n D)}

namespace Discrete
variable (hF : Discrete F)
include hF

variable [Nonempty D]

theorem law (U : Mat D) : Summable (fun y => probability n U (F y)) :=
  (hF.summable.hasSum.mapL (probability n U)).summable

theorem root_summable (U V : Mat D) :
    Summable (fun y => √(probability n U (F y)) * √(probability n V (F y))) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    (fun y => arithmetic (Observations.positive (hF.positive y) U)
      (Observations.positive (hF.positive y) V))
    (((hF.law U).add (hF.law V)).div_const 2)

theorem lower (U V : Mat D) :
    ‖cross n U V (∑' y, F y)‖ ≤ ∑' y, √(probability n U (F y)) * √(probability n V (F y)) := by
  have hs := hF.summable.hasSum.mapL (cross n U V)
  rw [← hs.tsum_eq]
  exact (norm_tsum_le_tsum_norm hs.summable.norm).trans
    (hs.summable.norm.tsum_le_tsum (fun y => root (hF.positive y) U V) (hF.root_summable U V))

theorem sensitivity (ha : Balanced A r₀) :
    (∑ x, information (fun t =>
      ∑' y, √(Integrated.law F 1 y) * √(Integrated.law F (gate (A x) (circle t)) y))) ≤
      ENNReal.ofReal ((r₀:ℝ)*n) := by
  refine envelope hF.valid ha _ (fun x t => ?_)
  simpa only [probability_eq,Integrated.law] using hF.lower 1 (gate (A x) (circle t))

end Discrete
end Observations
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
