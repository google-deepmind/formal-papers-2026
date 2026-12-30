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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockFactor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# At the cutoff all matched coefficients are exact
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

theorem scaled_cell (k : ℕ) (u : Row (Slot ι) n) :
    (enlarged P R k).sizes u *
      (∫ t, (enlarged P R k).word (stamps u t) ∂cube n) =
    R.sizes u *
      ∫ t, moment (sample P) k (stamps u t) * R.word (stamps u t) ∂cube n := by
  simp_rw [enlarged_word,enlarged_sizes,integral_const_mul,inv_pow]
  have h : (scale M k : ℂ)^n ≠ 0 := pow_ne_zero _ (scale_ne M k)
  rw [mul_comm _ (R.sizes u),mul_assoc,mul_inv_cancel_left₀ h]

theorem even_coefficient (hk : 2 * n ≤ k) :
    Dyson.coefficient (enlarged P R k) 1 (enlarged P R k).word (2*n) [] = R.term P n := by
  rw [Dyson.cube_formula _ (enlarged P R k).word_tested,← R.dyson_eq P,Receiver.dyson]
  simp_rw [scaled_cell,fun u t => vacuum_wick P u t hk]

theorem odd_coefficient (hk : 2 * n + 1 ≤ k) :
    Dyson.coefficient (enlarged P R k) 1 (enlarged P R k).word (2*n+1) [] = 0 := by
  rw [Dyson.cube_formula _ (enlarged P R k).word_tested]
  simp only [scaled_cell,fun u t => vacuum_odd P u t hk,zero_mul,integral_zero,mul_zero,
      sum_const_zero]

theorem partial_exact (hk : 2 * n ≤ k) :
    Dyson.partialSum (enlarged P R k) 1 (enlarged P R k).word (2*n) [] =
      ∑ i ∈ range n, R.term P i := by
  unfold Dyson.partialSum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih (by omega),
      even_coefficient _ _ (by omega),odd_coefficient _ _ (by omega),add_zero]


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
