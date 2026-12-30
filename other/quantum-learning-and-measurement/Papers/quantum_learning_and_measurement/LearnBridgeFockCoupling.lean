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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockDense
public import Papers.quantum_learning_and_measurement.LearnBridgeSpectralField
public import Papers.quantum_learning_and_measurement.LearnBridgeWickReceiver

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bounded Hamiltonians of a stationary matrix-valued spectrum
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

/-- `coupling` is given by `∑ i, (R.strength i : ℂ) • action (field k (P.field i t)) (R.field i
t)`. -/
def coupling (k : ℕ) (t : ℝ) : Op (Joint (Space P.Space) H) :=
  ∑ i, (R.strength i : ℂ) • action (field k (P.field i t)) (R.field i t)

/-- `motion` is given by `-Complex.I • coupling P R k t`. -/
def motion (k : ℕ) (t : ℝ) := -Complex.I • coupling P R k t

theorem coupling_strong (k : ℕ) : StronglyMeasurable (coupling P R k) := by
  unfold coupling
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
  exact (tensor_measurable
    ((field_continuous k).comp_stronglyMeasurable (P.field_continuous i).stronglyMeasurable)
        (R.strong i)).const_smul (R.strength i : ℂ)

theorem coupling_self (k : ℕ) (t : ℝ) : IsSelfAdjoint (coupling P R k t) := by
  change star _ = _
  simp only [coupling,star_sum,star_smul,tensor_adjoint,Complex.star_def,Complex.conj_ofReal,
    (field_self _ _).star_eq,(R.hermitian _ _).star_eq]

theorem motion_skew (k : ℕ) : Skew (motion P R k) := by
  intro t
  rw [motion,star_smul,(coupling_self P R k t).star_eq]
  simp

theorem strength_budget {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u : ι → X) (hb : 0 ≤ b) (h : ∀ i, ‖u i‖ ≤ b) :
    ‖∑ i, (R.strength i : ℂ) • u i‖ ≤ G*b := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right R.total hb))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (R.nonneg i)]
  exact mul_le_mul_of_nonneg_left (h i) (R.nonneg i)

theorem motion_norm (k : ℕ) (t : ℝ) :
    ‖motion P R k t‖ ≤ 2 * G * √M * √(k:ℝ) := by
  rw [motion,norm_smul,norm_neg,Complex.norm_I,one_mul,
    show 2 * G * √M * √(k:ℝ) = G * (2 * √(k:ℝ) * √M) by ring]
  refine strength_budget R _ (by positivity) fun i => ?_
  refine (action_bound _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (R.small _ _)).trans ?_)
  exact (field_bound _ _).trans (mul_le_mul_of_nonneg_left (P.field_bound _ _) (by positivity))

theorem motion_generator (k : ℕ) :
    Generator (motion P R k) (2 * G * √M * √(k:ℝ)) :=
  ⟨(coupling_strong P R k).const_smul (-Complex.I),motion_norm P R k⟩


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
