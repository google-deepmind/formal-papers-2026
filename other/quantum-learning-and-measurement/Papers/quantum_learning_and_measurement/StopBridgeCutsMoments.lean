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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsSecond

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

omit [DecidableEq B] in
theorem sum_pair (a b : Col B) (q : X → ℝ) (M : X → Mat B) :
    pair a ((∑ x, (q x:ℂ) • M x) * b) = ∑ x, (q x:ℂ) * pair a (M x * b) := by
  simp only [Matrix.sum_mul,pair,Matrix.mul_sum,Matrix.sum_apply,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]

theorem first [Nonempty D] (h : TwoDesign q v) (hw : Wᴴ * W = 1) (a : Col B) :
    ∑ x, q x * weight (projection E (v x) * (W*a)) = weight a / dim D := by
  have hh := sum_pair a a q (fun x => compression W (v x))
  rw [compression_mean h hw,Matrix.smul_mul,Matrix.one_mul,pair_scale,pair_self] at hh
  simp only [fun x => compression_weight W (h.unit x) a] at hh
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_div,div_eq_inv_mul]
  simp only [Complex.ofReal_mul]
  exact hh.symm

theorem second [Nonempty D] (h : TwoDesign q v) (hw : Wᴴ * W = 1) (a : Col B) :
    ∑ x, q x * weight (compression W (v x) * a) ≤ gamma B D * weight a / dim D := by
  have hh := pair_le (compression_second h hw) a
  rw [sum_pair,Matrix.smul_mul,Matrix.one_mul,pair_scale,pair_self] at hh
  have hp (x : X) : pair a ((compression W (v x) * compression W (v x)) * a) =
      (weight (compression W (v x) * a) : ℂ) := by
    rw [← pair_self,pair_act,compression_adjoint,Matrix.mul_assoc]
  simp only [hp,← Complex.ofReal_mul,← Complex.ofReal_sum] at hh
  rw [mul_div_right_comm]
  exact_mod_cast hh

omit [DecidableEq B] [DecidableEq D] in
theorem gamma_pos (B D : Type) [Fintype B] [Fintype D] : 0 < gamma B D := by
  unfold gamma dim
  positivity

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
