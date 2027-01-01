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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsVectors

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

open Phase.Certification.Finite (pair_linear)

/-- `halfRoot` is given by `↑(√(1/2 : ℝ))`. -/
def halfRoot : ℂ := ↑(√(1/2 : ℝ))

theorem halfRoot_square : conj halfRoot * halfRoot = 1/2 := by
  rw [halfRoot,Complex.conj_ofReal,← Complex.ofReal_mul,← sq,sq_sqrt (by norm_num),
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]

/-- `mix` is given by `halfRoot • (u + y)`. -/
def mix (u y : Col D) := halfRoot • (u + y)

omit [DecidableEq D] in
theorem project_apply (u a : Col D) : project u * a = pair u a • u := by
  rw [project,Matrix.mul_assoc,pair]
  ext i j
  cases j
  rw [Matrix.mul_apply,Fintype.sum_unique,Matrix.smul_apply,smul_eq_mul,mul_comm]

variable {y : Col D}

omit [DecidableEq D] in
theorem mix_unit (hu : weight u = 1) (hy : weight y = 1) (ho : pair u y = 0) :
    weight (mix u y) = 1 := by
  apply Complex.ofReal_injective
  rw [← pair_self,mix,pair_linear,pair_scale,pair_scale,pair_add,pair_add,pair_self,
    pair_self,hu,hy,← pair_adj u y,ho,map_zero,Complex.ofReal_one]
  linear_combination 2 * halfRoot_square

omit [DecidableEq D] in
theorem mix_component (hu : weight u = 1) (ho : pair u y = 0) :
    pair u (mix u y) = halfRoot := by
  rw [mix,pair_scale,pair_add,pair_self,hu,ho,add_zero,Complex.ofReal_one,mul_one]

theorem mix_overlap (hu : weight u = 1) (hy : weight y = 1) (ho : pair u y = 0) (z : ℂ) :
    pair (mix u y) (turn u z * mix u y) = (1/2:ℂ) * z + (1/2:ℂ) * 1 := by
  rw [turn,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,project_apply,
    pair_add,pair_self,mix_unit hu hy ho,Complex.ofReal_one,pair_scale,pair_scale,
    ← pair_adj u (mix u y),mix_component hu ho]
  linear_combination (z-1) * halfRoot_square

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
