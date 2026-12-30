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

public import Papers.quantum_learning_and_measurement.LearnBridgePauliRead

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact simulation of the one-spin data by full-exposure controls
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Spin
namespace Actual
open Probe (Op)
open Setting (send)
open Joint (atom atom_norm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a T b l r t : ℝ}

namespace Laboratory
variable (R : Laboratory) (imag : Bool) [CompleteSpace E]

theorem insert_run (C : Clock) (isY : Bool) (c : ℂ) (hc : ‖c‖ = 1)
    (M : Bath E a) (hl : l ≤ b) (hr : b ≤ r) (z : ℂ) (v : E) :
    (R.insert b C isY c hc).run M l r z v =
      R.run M b r (update isY true (z*c)) (outcome isY true (C.run M l b (prepare isY v))) +
      R.run M b r (update isY false (z*c)) (outcome isY false (C.run M l b (prepare isY v))) := by
  change Register.run (R.drive.insert C isY b).system
    (Register.switch isY (R.read (update isY true (z*c))) (R.read (update isY false (z*c))))
    M l r v = _
  rw [Drive.insert_system]
  exact Register.switch_run R.drive.system C isY _ _ M hl hr v

theorem works (L : Plan l r) (M : Bath E a) {z : ℂ} (hz : ‖z‖ = 1) (v : E) :
    (build imag L).run M l r z v = L.mass M imag z v := by
  induction L generalizing v z with
  | finish hl => exact last_run imag M hl hz v
  | step hl C isY c hc tail ih =>
    rw [build,insert_run _ _ _ _ _ _ hl tail.ordered,ih (update_unit _ _ hz hc),
      ih (update_unit _ _ hz hc),Plan.mass]

/-- `setting` is given by `⟨R.drive.system,R.read 1,R.contract 1 norm_one⟩`. -/
def setting : Setting (Q R.K) (Q R.K) :=
  ⟨R.drive.system,R.read 1,R.contract 1 norm_one⟩

theorem data (L : Plan 0 T) (M : Bath E a) (ha : 0 ≤ a) :
    (build imag L).setting.born T M = L.mass M imag 1 M.e :=
  ((build imag L).setting.born_mass M ha L.ordered).trans (works imag L M norm_one _)

theorem mixture (B : Bit T) (M : Bath E a) (ha : 0 ≤ a) :
    B.read M = B.setting.plans.avg (fun L => (build B.quadrature L).setting.born T M) := by
  rw [B.plans_mass]
  simp only [sweepMass,data _ _ M ha]


end Laboratory
end Actual
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
