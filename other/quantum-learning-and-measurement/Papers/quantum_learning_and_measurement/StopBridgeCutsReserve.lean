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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsCredit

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
variable {L : I → Type} [∀ i, Fintype (L i)]
  {Y' : I → Type} [∀ i, Fintype (Y' i)]
  {R' : ∀ i, Matrix (L i) B ℂ}
variable {F : Flow D B Y} {S' : ℝ} {fresh : Bool} {cap : ℕ}

omit [DecidableEq D] in
theorem amplification_bound [Nonempty D] (hs : 0 ≤ S) :
    amplification D (reserve D S) S ≤ exp 1 := by
  have hd := dim_pos (n:=D)
  have hr := reserve_pos D hs
  rw [amplification,exp_le_exp,div_le_iff₀ (mul_pos hd hr),one_mul,reserve]
  field_simp
  linarith

omit [DecidableEq D] in
theorem price_bound [Nonempty D] (hs : 0 ≤ S) :
    amplification D (reserve D S) S * price D (reserve D S) z ≤ blockRate D S * ‖z-1‖^2 := by
  have hd := dim_pos (n:=D)
  have hr := reserve_pos D hs
  refine (mul_le_mul_of_nonneg_right (amplification_bound hs) (price_nonneg D hr z)).trans ?_
  rw [price,blockRate,reserve]
  have hh := mul_nonneg (exp_pos 1).le (sq_nonneg ‖z-1‖)
  have h0 := div_nonneg hh hd.le
  exact le_of_sub_nonneg (by convert h0 using 1;ring)

omit [DecidableEq B] [DecidableEq D] in
theorem edge_bound [Nonempty D] (hb : 2 ≤ Fintype.card B) (hR : 0 < R) :
    1 + gamma B D / R ≤ amplification D R (edge B D false) := by
  have hh := div_le_div_of_nonneg_right (gamma_edge (D:=D) hb) hR.le
  refine (add_le_add le_rfl hh).trans ?_
  rw [show 3 * (edge B D false:ℝ) / dim D / R =
      3 * edge B D false / (dim D * R) by field_simp,add_comm]
  exact add_one_le_exp _

omit [DecidableEq B] [DecidableEq D] in
theorem incoming [Nonempty D] (hc : fresh = true ∨ 2 ≤ Fintype.card B)
    (hR : 0 < R) (hq : ∀ x, 0 ≤ q x) (a : Col B) (b : X → Col B)
    (hf : fresh = true → ∀ x, b x = a) :
    (1 + gamma B D / R) * potential q a b ≤
      amplification D R (edge B D fresh) * potential q a b := by
  cases fresh with
  | false =>
    exact mul_le_mul_of_nonneg_right (edge_bound (D:=D) (hc.resolve_left (by decide)) hR)
      (potential_nonneg hq _ _)
  | true =>
    rw [show b = (fun _ => a) from funext (hf rfl),potential_zero,mul_zero,mul_zero]

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
