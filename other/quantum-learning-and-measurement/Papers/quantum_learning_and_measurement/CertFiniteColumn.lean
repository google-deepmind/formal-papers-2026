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

public import Papers.quantum_learning_and_measurement.CertFiniteQuartic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The energy in one column of the randomized frame
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

variable {F : Matrix D T ℂ}

/-- `column` is given by `fun i => F i j * conj (y i)`. -/
def column (F : Matrix D T ℂ) (y : Ket D) (j : T) : D → ℂ :=
  fun i => F i j * conj (y i)

omit [DecidableEq D] [Fintype T] [DecidableEq T] in
theorem col_energy (h : ∀ i j, ‖F i j‖ = 1) (y : Ket D) (j : T) :
    energy (column F y j) = ‖y‖^2 := by
  simp only [energy,column,norm_mul,Complex.norm_conj,h,one_mul,EuclideanSpace.norm_sq_eq]

omit [DecidableEq D] [Fintype T] [DecidableEq T] in
theorem coef_formula (F : Matrix D T ℂ) (y : Ket D) (j : T) (x : Draw D) :
    (act (frame F x)ᴴ y) j =
     conj (rowSum (column F y j) x) / (Real.sqrt (dim D):ℂ) := by
  simp only [act,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,
    frame,Matrix.of_apply,Complex.star_def,rowSum,column,map_sum,map_mul,map_div₀,
    Complex.conj_ofReal,starRingEnd_self_apply,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq D] [Fintype T] [DecidableEq T] in
theorem coef_sq (F : Matrix D T ℂ) (y : Ket D) (j : T) (x : Draw D) :
    ‖(act (frame F x)ᴴ y) j‖^2 = ‖rowSum (column F y j) x‖^2 / dim D := by
  rw [coef_formula,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt (by unfold dim; positivity)]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
