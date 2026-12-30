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

public import Papers.quantum_learning_and_measurement.LearnBridgePauliSplice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A full-duration unitary Pauli experiment for every deterministic pulse program
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Spin
namespace Actual
open Probe (Op coin coin_bounds)
open Setting (send)
open Joint (atom atom_norm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a T b l r t : ℝ}

/-- Fields of `Laboratory` for A full-duration unitary Pauli experiment for every deterministic
pulse program: `K`, `drive`, `read`, `contract`. -/
structure Laboratory where
  /-- `Laboratory.K` has type `Type`. -/
  K : Type
  [normK : NormedAddCommGroup K]
  [innerK : InnerProductSpace ℂ K]
  [completeK : CompleteSpace K]
  [finiteK : FiniteDimensional ℂ K]
  /-- `Laboratory.drive` has type `Drive K`. -/
  drive : Drive K
  /-- `Laboratory.read` has type `ℂ → Op (Q K)`. -/
  read : ℂ → Op (Q K)
  /-- `Laboratory.contract` has type `∀ z, ‖z‖ = 1 → ‖read z‖ ≤ 1`. -/
  contract : ∀ z, ‖z‖ = 1 → ‖read z‖ ≤ 1

attribute [instance] Laboratory.normK Laboratory.innerK Laboratory.completeK Laboratory.finiteK

namespace Laboratory
variable (R : Laboratory) (imag : Bool)

/-- `last` in A full-duration unitary Pauli experiment for every deterministic pulse program. -/
def last (imag : Bool) : Laboratory where
  K := ℂ
  drive := Drive.bare
  read z := (Real.sqrt (coin imag z) : ℂ) • 1
  contract z hz := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (Real.sqrt_le_one.mpr (coin_bounds imag hz).2)

/-- `insert` in A full-duration unitary Pauli experiment for every deterministic pulse program. -/
def insert (b : ℝ) (C : Clock) (isY : Bool) (c : ℂ) (hc : ‖c‖ = 1) : Laboratory where
  K := Q R.K
  drive := R.drive.insert C isY b
  read z := Register.switch isY (R.read (update isY true (z*c))) (R.read (update isY false (z*c)))
  contract _ hz := Register.switch_bound _ (R.contract _ (update_unit _ _ hz hc))
    (R.contract _ (update_unit _ _ hz hc))

/-- `build` in A full-duration unitary Pauli experiment for every deterministic pulse program. -/
def build (imag : Bool) : {l r : ℝ} → Plan l r → Laboratory
  | _, _, .finish _ => last imag
  | _, _, .step (b := b) _ C isY c hc tail => (build imag tail).insert b C isY c hc

/-- `run` is given by `Register.run R.drive.system (R.read z) M l r v`. -/
def run (M : Bath E a) (l r : ℝ) (z : ℂ) (v : E) :=
  Register.run R.drive.system (R.read z) M l r v

theorem last_run (M : Bath E a) (hl : l ≤ r) {z : ℂ} (hz : ‖z‖ = 1) (v : E) :
    (last imag).run M l r z v = coin imag z * ‖v‖^2 := by
  let S := Drive.bare.system
  let w := Feedback.outgoing M S l r (atom v S.e)
  let c := (Real.sqrt (coin imag z) : ℂ)
  have he : send (c • (1:Op (Q ℂ))) w = c • w := by
    change Readout.sendL (c • (1:Op (Q ℂ))) w = _
    rw [map_smul,smul_apply]
    exact congrArg (c • ·) (Readout.send_one w)
  change ‖send (c • (1:Op (Q ℂ))) w‖^2 = _
  rw [he,norm_smul,show ‖w‖ = ‖v‖ from by
    unfold w
    rw [Feedback.outgoing_norm _ _ hl,atom_norm,S.unit,mul_one]]
  rw [mul_pow,show ‖c‖ = Real.sqrt (coin imag z) from
    (Complex.norm_real _).trans (Real.norm_of_nonneg (Real.sqrt_nonneg _)),
    Real.sq_sqrt (coin_bounds imag hz).1]


end Laboratory
end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
