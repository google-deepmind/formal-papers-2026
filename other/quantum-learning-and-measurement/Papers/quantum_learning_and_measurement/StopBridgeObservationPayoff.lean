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

public import Papers.quantum_learning_and_measurement.StopBridgeObservationDecision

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

theorem price (P : Decision Ω) {C : Fin n → Mat (D × D)} (hc : ∀ i, Channel (C i))
    (b : Bool) :
    (∫ y, P.weight b y ∂W.queries C) = rp (W.coarse P b) (tensor C) := by
  have hp (y : Ω) : 0 ≤ rp (W.density y) (tensor C) :=
    rp_nonneg (W.properties.2.2.1 y) (tensor_psd _ (fun i => (hc i).1))
  have h := (W.integrable (tensor C)).aemeasurable.ennreal_ofReal
  rw [queries,integral_withDensity_eq_integral_toReal_smul₀ h
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  change _ = evaluate (tensor C) (∫ y, P.weight b y • W.density y ∂W.mass)
  rw [← (evaluate (tensor C)).integral_comp_comm (W.integrable_coarse P b)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hp y),map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  rfl

theorem criterion (P : Decision Ω) {J : Mat (D × D)} (hj : Channel J) :
    (∫ y, P.accept y ∂W.assigned J) = rp (W.coarse P true) (copies n J) :=
  W.price P (fun _ => hj) true

theorem on_target (P : Decision Ω) (hu : Uᴴ * U = 1) :
    (∫ y, P.accept y ∂W.distribution U) = Integrated.law (W.coarse P) U true :=
  (W.unitary U) ▸ W.criterion P (unitary_channel U hu)

end Record
end Observations
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
