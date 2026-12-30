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

public import Papers.quantum_learning_and_measurement.StopBridgeObservationRaw
public import Papers.quantum_learning_and_measurement.StopBridgeDominated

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

/-- Fields of `Discrete` for the companion construction: `positive`, `normalized`. -/
structure Discrete (F : Z → Mat (Slots n D)) : Prop where
  /-- `Discrete.positive` has type `∀ y, (F y).PosSemidef`. -/
  positive : ∀ y, (F y).PosSemidef
  /-- `Discrete.normalized` in the companion construction. -/
  normalized : ∀ C : Fin n → Mat (D × D), (∀ i, Channel (C i)) →
    (∑' y, (F y * tensor C).trace) = 1

theorem depolarizing (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] :
    Channel ((Fintype.card D:ℝ)⁻¹ • (1:Mat (D × D))) := by
  refine ⟨Matrix.PosSemidef.one.smul (by positivity),?_⟩
  have he (R : Mat (D × D)) (c : ℝ) : traceOut (c • R) = c • traceOut R := by
    ext i j
    simp [traceOut,smul_sum]
  have hd : (Fintype.card D:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [he,traceOut_one]
  ext i j
  simp [Complex.real_smul,hd]

theorem copies_mixed (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) :
    tensor (M:=n) (fun _ => (Fintype.card D:ℝ)⁻¹ • (1:Mat (D × D))) =
      ((Fintype.card D:ℝ)⁻¹)^n • (1:Mat (Slots n D)) := by
  change copies n _ = _
  rw [copies_smul,copies_one]

theorem trace_bound (hp : M.PosSemidef) : ‖M‖ ≤ M.trace.re := by
  have h := Phase.Radius.opnorm_le_trace M
  rwa [QuantumLearning.Block.Lower.traceNorm,CFC.abs_of_nonneg M hp.nonneg] at h

end Observations
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
