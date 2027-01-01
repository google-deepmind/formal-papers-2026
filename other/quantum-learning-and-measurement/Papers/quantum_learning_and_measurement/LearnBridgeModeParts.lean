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

public import Papers.quantum_learning_and_measurement.LearnBridgeRealModulation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two-sided power and order-sensitive recombination of the four overlaps
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Spectrum

variable (P : Spectrum ι M) (n : ℤ)

/-- `both` is given by `P.power n + P.power (-n)`. -/
def both := P.power n + P.power (-n)

theorem both_nonneg : 0 ≤ P.both n := add_nonneg (P.power_nonneg _) (P.power_nonneg _)

theorem both_bound : P.both n ≤ 2*M := by
  rw [two_mul]
  exact add_le_add (P.power_bound _) (P.power_bound _)

theorem both_total : HasSum P.both (4 * P.ν.real Set.univ) := by
  have h := (Equiv.neg ℤ).hasSum_iff.mpr P.power_total
  rw [show 4*P.ν.real Set.univ = 2*P.ν.real Set.univ + 2*P.ν.real Set.univ by ring]
  exact P.power_total.add h

theorem both_sum :
    P.both n = 2 * ∑ a : Channel ι, ‖P.component n a‖^2 := by
  rw [both,← P.power_trace,← P.power_trace,← sum_add_distrib,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [P.coefficient_parts,P.coefficient_neg_parts,Fintype.sum_bool,add_comm,
    parallelogram_law_with_norm ℂ,norm_smul,Complex.norm_I,one_mul,add_comm]

theorem component_le (a : Channel ι) :
    ‖P.component n a‖^2 ≤ P.both n / 2 := by
  rw [P.both_sum,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact single_le_sum (f := fun a => ‖P.component n a‖^2)
    (fun _ _ => by positivity) (mem_univ a)

/-- `combine` is given by `f false false + f true true + Complex.I * f true false - Complex.I * f
false true`. -/
def combine (f : Bool → Bool → ℂ) :=
  f false false + f true true + Complex.I * f true false - Complex.I * f false true

theorem combine_sub (f g : Bool → Bool → ℂ) :
    combine f - combine g = combine fun a b => f a b - g a b := by
  unfold combine
  ring

theorem combine_bound (f : Bool → Bool → ℂ) :
    ‖combine f‖ ≤ ∑ a, ∑ b, ‖f a b‖ := by
  rw [combine,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul]
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul]
  linarith [norm_add_le (f false false) (f true true)]

/-- `mixed` is given by `inner ℂ (P.component n a) (P.component n b)`. -/
def mixed (a b : Channel ι) := inner ℂ (P.component n a) (P.component n b)

theorem mode_parts (i j : ι) :
    P.mode i j n = combine (fun b c => P.mixed n (i,b) (j,c)) := by
  rw [P.mode_gram,P.coefficient_parts,P.coefficient_parts]
  simp only [combine,mixed,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]


end Spectrum
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
