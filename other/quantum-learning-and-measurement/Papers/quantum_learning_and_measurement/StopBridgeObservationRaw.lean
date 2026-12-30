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

public import Papers.quantum_learning_and_measurement.StopBridgeObservationFidelity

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

theorem dominated_law (U : Mat D) : W.distribution U ≪ W.mass :=
  withDensity_absolutelyContinuous _ _

theorem measured (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    fidelity (W.distribution U) (W.distribution V) = agreement W.mass W.density U V := by
  have hU := W.certain hu
  have hV := W.certain hv
  exact density_formula (W.dominated_law U) (W.dominated_law V) (W.derivative U) (W.derivative V)

theorem measured_bounds (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    fidelity (W.distribution U) (W.distribution V) ∈ Set.Icc (0:ℝ) 1 :=
  (W.measured hu hv).symm ▸ W.tester.bounds hu hv

theorem integrated (ha : Balanced A r₀) :
    (∑ x, information (fun t =>
      fidelity (W.distribution 1) (W.distribution (gate (A x) (circle t))))) ≤
      ENNReal.ofReal ((r₀:ℝ)*n) := by
  have he (x : X) (t : ℝ) := W.measured (U:=1) (by simp)
    (gate_unitary (A x) (circle_norm t))
  simp_rw [he]
  exact W.tester.sensitivity ha

end Record
end Observations
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
