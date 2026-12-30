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

public import Papers.quantum_learning_and_measurement.CertFiniteIso

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# First and second moments of the complex row sum
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {D : Type} [Fintype D] [DecidableEq D]

/-- `rowSum` is given by `∑ i, phase (x i)*f i`. -/
def rowSum (f : D → ℂ) (x : Draw D) := ∑ i, phase (x i)*f i
/-- `energy` is given by `∑ i, ‖f i‖^2`. -/
def energy (f : D → ℂ) := ∑ i, ‖f i‖^2
/-- `cross` is given by `phase (x i) * conj (phase (x j))`. -/
def cross (x : Draw D) (i j : D) := phase (x i) * conj (phase (x j))

omit [DecidableEq D] in
theorem row_expand (f : D → ℂ) (x : Draw D) :
    ((‖rowSum f x‖^2:ℝ):ℂ) = ∑ i, ∑ j, cross x i j * (f i*conj (f j)) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj']
  simp only [rowSum,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,cross]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem row_average (f : D → ℂ) :
    (∑ x : Draw D, ‖rowSum f x‖^2) = count D * energy f := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,energy,Complex.ofReal_sum]
  simp only [row_expand]
  simp only [Complex.ofReal_pow]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,cross,pair_moment,Matrix.one_apply,mul_ite,
    mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Complex.mul_conj']

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
