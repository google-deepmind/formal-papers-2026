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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockTerms

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A summable majorant beyond the moving cutoff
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

/-- `major` is given by `8 * G^2 * (1 + 8*M)`. -/
def major (M G : ℝ) := 8 * G^2 * (1 + 8*M)

theorem scale_square (hM : 0 ≤ M) (G : ℝ) (n : ℕ) :
    (2 * (scale M (2*n) * G))^2 ≤ major M G * (n+1:ℝ) := by
  have h : (2 * √((2*n:ℕ):ℝ) * √M)^2 = 8 * n * M := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hM]
    push_cast
    ring
  have hs : (scale M (2*n))^2 ≤ 2 * (1 + 8*M) * (n+1:ℝ) := by
    unfold scale
    nlinarith [sq_nonneg (1 - 2 * √((2*n:ℕ):ℝ) * √M)]
  rw [mul_pow,mul_pow,major]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (sq_nonneg G))
    (sq_nonneg (2:ℝ))).trans_eq (by ring)

theorem diagonal (hM : 0 ≤ M) (G : ℝ) (n : ℕ) :
    bound (2 * (scale M (2*n) * G)) (2*n) ≤ bound (major M G) n := by
  have hf : (n.factorial : ℝ) * ((n:ℝ)+1)^n ≤ (2*n).factorial := by
    rw [two_mul]
    exact_mod_cast Nat.factorial_mul_pow_le_factorial
  have hm : 0 ≤ major M G := by unfold major; positivity
  have hn := pow_le_pow_left₀ (sq_nonneg _) (scale_square hM G n) n
  rw [← pow_mul,mul_pow (major M G)] at hn
  have hp : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hp' : 0 < ((2*n).factorial : ℝ) := by exact_mod_cast (2*n).factorial_pos
  rw [bound,bound,div_le_div_iff₀ hp' hp]
  refine (mul_le_mul_of_nonneg_right hn hp.le).trans ?_
  rw [mul_assoc,mul_comm (_^n) (n.factorial:ℝ)]
  exact mul_le_mul_of_nonneg_left hf (pow_nonneg hm _)

theorem tail_tends (hM : 0 ≤ M) (G : ℝ) :
    Tendsto (fun n : ℕ => bound (2 * (scale M (2*n) * G)) (2*n)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => ?_) (diagonal hM G)
    (QuantumLearning.Control.Series.bound_sum _).summable.tendsto_atTop_zero
  rw [bound,pow_mul]
  exact div_nonneg (pow_nonneg (sq_nonneg _) _) (Nat.cast_nonneg _)


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
