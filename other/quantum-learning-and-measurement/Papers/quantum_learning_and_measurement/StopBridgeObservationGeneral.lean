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

public import Papers.quantum_learning_and_measurement.StopBridgeObservationRows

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

variable {T : Type} {L : T → D → ℕ}

theorem density_sum (ht : Tester μ E) (h : Bounded L r₀) :
    (∑' x, information (fun t => agreement μ E 1 (gate (L x) (circle t)))) ≤
      ENNReal.ofReal ((r₀:ℝ) * n) :=
  sum_rows h (fun a => information (fun t => agreement μ E 1 (gate a (circle t)))) _
    (fun _ _ _ ha => ht.sensitivity ha)

theorem measured_sum (W : Record Ω D n) (h : Bounded L r₀) :
    (∑' x, information (fun t =>
      fidelity (W.distribution 1) (W.distribution (gate (L x) (circle t))))) ≤
      ENNReal.ofReal ((r₀:ℝ)*n) :=
  sum_rows h (fun a => information (fun t =>
    fidelity (W.distribution 1) (W.distribution (gate a (circle t))))) _
      (fun _ _ _ ha => W.integrated ha)

theorem arbitrary_sum [Nonempty D] (hF : Discrete F) (h : Bounded L r₀) :
    (∑' x, information (fun t =>
      ∑' y, √(law F 1 y) * √(law F (gate (L x) (circle t)) y))) ≤
      ENNReal.ofReal ((r₀:ℝ)*n) :=
  sum_rows h (fun a => information (fun t =>
    ∑' y, √(law F 1 y) * √(law F (gate a (circle t)) y))) _
      (fun _ _ _ ha => hF.sensitivity ha)

theorem discrete_sum [Nonempty D] (hF : Discrete F) (h : ∀ j, HasSum (fun x => L x j) r₀) :
    (∑' x, information (fun t =>
      ∑' y, √(law F 1 y) * √(law F (gate (L x) (circle t)) y))) ≤
      ENNReal.ofReal ((r₀:ℝ)*n) :=
  arbitrary_sum hF (bounded h)

end Observations
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
