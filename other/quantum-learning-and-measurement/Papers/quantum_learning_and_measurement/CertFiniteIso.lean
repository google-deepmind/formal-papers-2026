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

public import Papers.quantum_learning_and_measurement.CertFiniteFourier

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite uniform lottery of flat isometries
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

/-- `frame` is given by `Matrix.of fun i j => phase (x i) * F i j / (Real.sqrt (dim D) : ℂ)`. -/
def frame (F : Matrix D T ℂ) (x : Draw D) : Matrix D T ℂ :=
  Matrix.of fun i j => phase (x i) * F i j / (Real.sqrt (dim D) : ℂ)

omit [DecidableEq D] in
theorem normalizing :
    (Real.sqrt (dim D) : ℂ) * Real.sqrt (dim D) = (dim D : ℂ) := by
  rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (by unfold dim; positivity)]

omit [DecidableEq D] [Fintype T] in
theorem frame_gram [Nonempty D] {F : Matrix D T ℂ} (hF : Fᴴ * F = (dim D : ℂ) • 1)
    (x : Draw D) :
    (frame F x)ᴴ * frame F x = 1 := by
  have hd : (dim D : ℂ) ≠ 0 := by unfold dim; positivity
  ext i j : 1
  have hg := congrArg (fun A => A i j) hF
  change (Fᴴ*F) i j = _ at hg
  rw [Matrix.mul_apply] at hg
  rw [Matrix.mul_apply]
  have e (k : D) : (frame F x)ᴴ i k * frame F x k j = Fᴴ i k * F k j / (dim D : ℂ) := by
    simp only [frame,Matrix.of_apply,Matrix.conjTranspose_apply,Complex.star_def,
      map_div₀,map_mul,Complex.conj_ofReal,div_mul_div_comm,normalizing]
    rw [mul_mul_mul_comm,mul_comm (conj (phase _)),phase_unit,one_mul]
  simp only [e,← Finset.sum_div,hg,Matrix.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ hd]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
