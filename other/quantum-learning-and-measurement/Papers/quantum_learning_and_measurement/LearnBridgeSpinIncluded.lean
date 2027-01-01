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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpinPurify

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite laboratory bits are dominated by the purified control distance
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
namespace Spin
open Probe Volterra Joint

variable {l b r t : ℝ} {j : Fin 3} {g : Choice}

/-- `Rack.trial` has type `Trial` in finite laboratory bits are dominated by the purified control
distance. -/
def Rack.trial (R : Rack) : Trial where
  H := R.H
  G := R.G
  setting := ⟨R.system,R.read 1,R.contract 1 norm_one⟩

theorem trial_run (R : Rack) (M : Bath E a) (ha : 0 ≤ a) (hT : 0 ≤ T) :
    R.trial.read T M = R.run M 0 T 1 M.e :=
  R.trial.setting.born_mass M ha hT

variable [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem Plan.trial_read (P : Plan 0 T) (imag : Bool) (M : Bath E a) (ha : 0 ≤ a) :
    (P.purify imag).trial.read T M = P.mass M imag 1 M.e :=
  (trial_run _ M ha P.ordered).trans (P.purifies imag M norm_one _)

theorem Bit.mixture (B : Bit T) (M : Bath E a) (ha : 0 ≤ a) :
    B.read M = B.setting.plans.avg (fun P => (P.purify B.quadrature).trial.read T M) := by
  rw [B.plans_mass]
  simp only [sweepMass,Plan.trial_read _ _ M ha]

theorem Bit.le_dyson (B : Bit T) (M : Bath E a) (N : Bath F a) (ha : 0 < a) (hT : 0 ≤ T) :
    |B.read M - B.read N| ≤ dyson T M N := by
  rw [B.mixture M ha.le,B.mixture N ha.le]
  exact B.setting.plans.avg_bound fun _ => read_le_dyson ha hT _ _ _

theorem oneBit_le_dyson (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a) (N : Bath F a) :
    oneBit T M N ≤ dyson T M N :=
  oneBit_le (dyson_nonneg ha hT _ _) fun B => B.le_dyson M N ha hT

theorem dyson_eq_zero_iff (ha : 0 < a) (hT : 0 < T) (M : Bath E a) (N : Bath F a) :
    dyson T M N = 0 ↔ oneBit T M N = 0 :=
  ⟨fun h => le_antisymm ((oneBit_le_dyson ha hT.le M N).trans_eq h) (oneBit_nonneg T M N),
    finite_zero ha hT⟩


end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
