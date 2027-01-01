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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsLine

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}

theorem coefficient (hz : ‖z‖ = 1) :
    (z-1) + conj (z-1) + conj (z-1)*(z-1) = 0 := by
  have he := Complex.conj_mul' z
  rw [hz,Complex.ofReal_one,one_pow] at he
  rw [map_sub,map_one]
  linear_combination he

theorem real_coefficient (hz : ‖z‖ = 1) :
    -2 * (z-1).re = ‖z-1‖^2 := by
  have hh := coefficient hz
  rw [Complex.conj_mul'] at hh
  have hr := congrArg Complex.re hh
  simp only [Complex.add_re,Complex.conj_re,← Complex.ofReal_pow,
    Complex.ofReal_re,Complex.zero_re] at hr
  linarith only [hr]

theorem unitary (hu : weight u = 1) (hz : ‖z‖ = 1) :
    (turn u z)ᴴ * turn u z = 1 := by
  rw [turn,conjTranspose_add,conjTranspose_one,conjTranspose_smul,Complex.star_def,
    project_hermitian,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,project_idem hu,smul_smul,add_assoc,
    ← add_assoc ((z-1) • project u),← add_smul,← add_smul,coefficient hz,
    zero_smul,add_zero]

theorem extended_unitary {U : Mat D} (hu : Uᴴ * U = 1) :
    (extended E U)ᴴ * extended E U = 1 := by
  rw [extended_adjoint,extended_product,hu,extended,one_kronecker_one]

omit [Fintype B] in
theorem after_unitary {U : Mat D} (hu : Uᴴ * U = 1) (hw : Wᴴ * W = 1) :
    (extended E U * W)ᴴ * (extended E U * W) = 1 := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (extended E U)ᴴ,
    extended_unitary hu,Matrix.one_mul,hw]

omit [Fintype D] in
theorem turn_analytic (u : Col D) (i j : D) : Differentiable ℂ (fun z => turn u z i j) := by
  simp only [turn,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
