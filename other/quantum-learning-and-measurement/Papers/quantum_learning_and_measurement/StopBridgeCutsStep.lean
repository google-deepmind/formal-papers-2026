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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsMoments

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

theorem step (hw : Wᴴ * W = 1) (hu : weight u = 1) (hz : ‖z‖ = 1) (a b : Col B) :
    weight (W*a - extended E (turn u z)*(W*b)) =
      weight (a-b) - 2 * ((z-1) * pair a (compression W u * b)).re := by
  rw [weight_sub,weight_sub,weight_isometry (extended_unitary (unitary hu hz)),
    weight_isometry hw,weight_isometry hw,extended_turn,Matrix.add_mul,
    Matrix.one_mul,Matrix.smul_mul,pair_add,pair_scale,← compression_pair,
    pair_act W,← Matrix.mul_assoc,hw,Matrix.one_mul,Complex.add_re]
  ring

theorem step_split (hw : Wᴴ * W = 1) (hu : weight u = 1) (hz : ‖z‖ = 1) (a b : Col B) :
    weight (W*a - extended E (turn u z)*(W*b)) =
      weight (a-b) + ‖z-1‖^2 * weight (projection E u * (W*a)) +
      2 * ((z-1) * pair (compression W u * a) (a-b)).re := by
  rw [step hw hu hz,pair_act (compression W u),compression_adjoint,Matrix.mul_sub,
    pair_sub,compression_weight W hu,mul_sub,Complex.sub_re,
    Complex.mul_re (z-1) ((weight (projection E u * (W*a))):ℂ),
    Complex.ofReal_re,Complex.ofReal_im,← real_coefficient hz]
  ring

theorem step_bound (hw : Wᴴ * W = 1) (hu : weight u = 1) (hz : ‖z‖ = 1) (a b : Col B) :
    weight (W*a - extended E (turn u z)*(W*b)) ≤
      weight (a-b) + ‖z-1‖^2 * weight (projection E u * (W*a)) +
      2 * ‖z-1‖ * (√(weight (compression W u * a)) * √(weight (a-b))) := by
  rw [step_split hw hu hz,mul_assoc 2]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (pair_cauchy _ _) (norm_nonneg _)

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
