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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockCoupling

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The particle filtration for the system coupled to all channels
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)
open Wick
variable {ι : Type} [Fintype ι] {M G : ℝ}
    (P : Spectrum ι M) (R : Receiver ι H G)

omit [CompleteSpace H] in
theorem ceiling_as_action (q : ℕ) :
    ceiling E H q = action (cut E q) 1 := rfl

theorem motion_restrict (q k : ℕ) (t : ℝ) :
    motion P R k t * ceiling P.Space H q =
      -Complex.I • ∑ i, (R.strength i : ℂ) •
        action (field k (P.field i t) * cut P.Space q) (R.field i t) := by
  simp only [motion,coupling,smul_mul_assoc,sum_mul,ceiling_as_action,tensor_mul,mul_one]

theorem motion_step (q k : ℕ) (t : ℝ) :
    ceiling P.Space H (q+1) * (motion P R k t * ceiling P.Space H q) =
      motion P R k t * ceiling P.Space H q := by
  rw [motion_restrict]
  simp only [mul_smul_comm,mul_sum,ceiling_as_action,tensor_mul,one_mul,field_cut_support]

theorem motion_limited (q k : ℕ) (t : ℝ) :
    ‖motion P R k t * ceiling P.Space H q‖ ≤ 2 * G * √M * √(q+1:ℝ) := by
  rw [motion_restrict,norm_smul,norm_neg,Complex.norm_I,one_mul,
    show 2 * G * √M * √(q+1:ℝ) = G * (2 * √(q+1:ℝ) * √M) by ring]
  refine strength_budget R _ (by positivity) fun i => ?_
  refine (action_bound _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (R.small _ _)).trans ?_)
  exact (field_cut_norm _ _ _).trans (mul_le_mul_of_nonneg_left (P.field_bound _ _) (by positivity))

theorem motion_stable (q k : ℕ) (t : ℝ) (h : q < k) :
    motion P R k t * ceiling P.Space H q = motion P R (q+1) t * ceiling P.Space H q := by
  simp_rw [motion_restrict,field_cut_stable _ h]

/-- `spectral` in the particle filtration for the system coupled to all channels. -/
def spectral : Tower (Joint (Space P.Space) H) (2 * G * √M) where
  clip := ceiling P.Space H
  idem := ceiling_idem
  contract := ceiling_contract
  dense := ceiling_dense
  drive := motion P R
  rate := by
    have hG := (sum_nonneg fun i _ => R.nonneg i).trans R.total
    positivity
  bounded := motion_generator P R
  skew := motion_skew P R
  step := motion_step P R
  size := motion_limited P R
  stable := motion_stable P R


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
