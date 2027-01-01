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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockCoefficient

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normalizing the finite-cutoff receiver while rescaling the strengths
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

/-- `scale` is given by `1 + 2 * √(k:ℝ) * √M`. -/
def scale (M : ℝ) (k : ℕ) := 1 + 2 * √(k:ℝ) * √M

theorem scale_pos (M : ℝ) (k : ℕ) : 0 < scale M k := by unfold scale; positivity

theorem scale_ne (M : ℝ) (k : ℕ) : (scale M k : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (scale_pos _ _).ne'

/-- `normalized` is given by `(scale M k : ℂ)⁻¹ • action (field k (P.field i t)) (R.field i t)`.
-/
def normalized (k : ℕ) (i : ι) (t : ℝ) : Op (Joint (Space P.Space) H) :=
  (scale M k : ℂ)⁻¹ • action (field k (P.field i t)) (R.field i t)

theorem normalized_strong (k : ℕ) (i : ι) : StronglyMeasurable (normalized P R k i) :=
  (tensor_measurable ((field_continuous k).comp_stronglyMeasurable
    (P.field_continuous i).stronglyMeasurable) (R.strong i)).const_smul (scale M k : ℂ)⁻¹

theorem normalized_self (k : ℕ) (i : ι) (t : ℝ) :
    IsSelfAdjoint (normalized P R k i t) := by
  change star _ = _
  rw [normalized,star_smul,tensor_adjoint,(field_self _ _).star_eq,(R.hermitian _ _).star_eq]
  simp

theorem normalized_bound (k : ℕ) (i : ι) (t : ℝ) :
    ‖normalized P R k i t‖ ≤ 1 := by
  rw [normalized,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (scale_pos _ _).le,
    inv_mul_le_iff₀ (scale_pos _ _),mul_one]
  refine (action_bound _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (R.small _ _)).trans ?_)
  exact (field_bound _ _).trans ((mul_le_mul_of_nonneg_left (P.field_bound _ _) (by
      positivity)).trans
    (le_add_of_nonneg_left zero_le_one))

/-- `seed` is given by `atom (vacuum P.Space) R.input`. -/
def seed := atom (vacuum P.Space) R.input

theorem seed_norm : ‖seed P R‖ = ‖R.input‖ := by rw [seed,atom_norm,vacuum_norm,one_mul]

/-- `enlarged` in normalizing the finite-cutoff receiver while rescaling the strengths. -/
def enlarged (k : ℕ) : Receiver ι (Joint (Space P.Space) H) (scale M k * G) where
  input := seed P R
  initial := (seed_norm P R).trans_le R.initial
  observe := send R.observe
  contraction := send_bound R.contraction
  field := normalized P R k
  strong := normalized_strong P R k
  hermitian := normalized_self P R k
  small := normalized_bound P R k
  strength := fun i => scale M k * R.strength i
  nonneg i := mul_nonneg (scale_pos _ _).le (R.nonneg i)
  total := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left R.total (scale_pos _ _).le


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
