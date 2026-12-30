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

public import Papers.quantum_learning_and_measurement.StopBridgeObservationDensity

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

/-- Fields of `Tester` for the companion construction: `effects`, `normalized`. -/
structure Tester (μ : Measure Ω) (E : Ω → Mat (Slots n D)) : Prop where
  /-- `Tester.effects` has type `Positive μ E`. -/
  effects : Positive μ E
  /-- `Tester.normalized` in the companion construction. -/
  normalized : ∀ C : Fin n → Mat (D × D), (∀ i, Channel (C i)) →
    ((∫ y, E y ∂μ) * tensor C).trace = 1

namespace Tester
variable (ht : Tester μ E)
include ht

theorem valid : Valid (∫ y, E y ∂μ) := ⟨ht.effects.total,ht.normalized⟩

theorem normalized_gate (hu : Uᴴ * U = 1) :
    (∫ y, probability n U (E y) ∂μ) = 1 :=
  (ht.effects.mean U).trans (anchor ht.valid hu)

theorem bounds (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    agreement μ E U V ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨(norm_nonneg _).trans (ht.effects.lower U V),?_⟩
  have hi := ht.effects.integrable U
  have hj := ht.effects.integrable V
  have hm := (hi.add hj).div_const 2
  refine (integral_mono_ae (ht.effects.common U V) hm (ht.effects.2.mono fun _ h =>
    arithmetic (positive h U) (positive h V))).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_div,integral_add hi hj,ht.normalized_gate hu,ht.normalized_gate hv]
  norm_num

theorem sensitivity (ha : Balanced A r₀) :
    (∑ x, information (fun t => agreement μ E 1 (gate (A x) (circle t)))) ≤
      ENNReal.ofReal ((r₀:ℝ) * n) :=
  envelope ht.valid ha _ (fun _ _ => ht.effects.lower 1 _)

end Tester
end Observations
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
