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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsFirst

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

/-- `gamma` is given by `min 1 ((dim B+1)/(dim D+1))`. -/
def gamma (B D : Type) [Fintype B] [Fintype D] := min 1 ((dim B+1)/(dim D+1))

omit [DecidableEq D] in
theorem compression_contract (hw : Wᴴ * W = 1) (hu : weight u = 1) :
    compression W u * compression W u ≤ compression W u := by
  have hh : (compression W u * compression W u).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,compression_adjoint]
  refine le_of_pair hh (compression_adjoint W u) fun a => ?_
  rw [Matrix.mul_assoc,compression_weight W hu]
  have he : pair (compression W u * a) (compression W u * a) =
      pair a (compression W u * (compression W u * a)) := by
    rw [pair_act,compression_adjoint]
  rw [← he,pair_self,compression,Matrix.mul_assoc,Matrix.mul_assoc]
  exact_mod_cast weight_adjoint_le hw (projection E u * (W*a))

theorem compression_simple [Nonempty D] (h : TwoDesign q v) (hw : Wᴴ * W = 1) :
    ∑ x, (q x:ℂ) • (compression W (v x) * compression W (v x)) ≤
      (dim D:ℂ)⁻¹ • (1:Mat B) := by
  rw [← compression_mean h hw]
  refine sum_le_sum fun x _ => ?_
  rw [Matrix.le_iff,← smul_sub]
  exact (Matrix.le_iff.mp (compression_contract hw (h.unit x))).smul
    (show (0:ℂ) ≤ q x by exact_mod_cast h.nonneg x)

theorem compression_second [Nonempty D] (h : TwoDesign q v) (hw : Wᴴ * W = 1) :
    ∑ x, (q x:ℂ) • (compression W (v x) * compression W (v x)) ≤
      (((gamma B D)/(dim D):ℝ):ℂ) • (1:Mat B) := by
  rw [gamma]
  rcases le_total 1 ((dim B + 1)/(dim D+1)) with h1 | h1
  · rw [min_eq_left h1,one_div,Complex.ofReal_inv]
    exact compression_simple h hw
  rw [min_eq_right h1,show (dim B+1)/(dim D+1)/dim D = (dim B+1)/den D by
    simp only [den,div_eq_mul_inv,_root_.mul_inv_rev,mul_assoc]]
  exact compression_dim h hw

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
