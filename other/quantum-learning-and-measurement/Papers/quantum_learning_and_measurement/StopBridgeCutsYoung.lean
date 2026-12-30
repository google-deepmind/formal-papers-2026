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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsPotential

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

theorem young {x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 < R) :
    2 * x * √(a*b) ≤ a/R + R*x^2*b := by
  have hh := two_mul_le_add_sq (√a) (R*x*√b)
  rw [mul_pow,sq_sqrt hb,sq_sqrt ha] at hh
  rw [sqrt_mul ha]
  field_simp
  linarith only [hh]

theorem propagate [Nonempty D] (h : TwoDesign q v) (hw : Wᴴ * W = 1) (hz : ‖z‖ = 1)
    (a : Col B) (b : X → Col B) (hR : 0 < R) :
    potential q (W*a) (update W v z b) ≤
      (1 + gamma B D / R) * potential q a b +
      (1+R) * ‖z-1‖^2 * (weight a / dim D) := by
  refine (difference h hw hz a b).trans ?_
  rw [show gamma B D * weight a / dim D * potential q a b =
    (gamma B D * potential q a b) * (weight a / dim D) by ring]
  have hh := young (x:=‖z-1‖)
    (mul_nonneg (gamma_pos B D).le (potential_nonneg h.nonneg a b))
    (div_nonneg (weight_nonneg a) (dim_pos (n:=D)).le) hR
  exact le_trans (add_le_add le_rfl hh) (le_of_eq (by ring))

theorem tree [Nonempty D] (h : TwoDesign q v) (hw : Wᴴ * W = 1) (hz : ‖z‖ = 1)
    (hs : ‖z - 1‖ = 2 * ε) (a : Col B) (b : X → Col B) (hR : 0 < R) :
    potential q (W*a) (update W v z b) ≤
      (1 + gamma B D / R) * potential q a b +
      4 * (1+R) * ε^2 * weight a / dim D := by
  refine (propagate h hw hz a b hR).trans_eq ?_
  rw [hs]
  ring

theorem fresh [Nonempty D] (h : TwoDesign q v) (hw : Wᴴ * W = 1) (hz : ‖z‖ = 1)
    (a : Col B) :
    potential q (W*a) (update W v z (fun _ => a)) ≤ ‖z-1‖^2 * (weight a / dim D) := by
  simpa only [potential_zero,mul_zero,sqrt_zero,add_zero,zero_add] using
    difference h hw hz a (fun _ => a)

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
