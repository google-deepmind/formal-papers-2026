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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsStep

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

/-- `potential` is given by `∑ x, q x * weight (a-b x)`. -/
def potential (q : X → ℝ) (a : Col B) (b : X → Col B) :=
  ∑ x, q x * weight (a-b x)

/-- `update` is given by `fun x => extended E (turn (v x) z) * (W*b x)`. -/
def update (W : Matrix (D × E) B ℂ) (v : X → Col D) (z : ℂ) (b : X → Col B) :=
  fun x => extended E (turn (v x) z) * (W*b x)

omit [DecidableEq B] in
theorem potential_nonneg (hq : ∀ x, 0 ≤ q x) (a : Col B) (b : X → Col B) :
    0 ≤ potential q a b :=
  sum_nonneg fun x _ => mul_nonneg (hq x) (weight_nonneg _)

omit [DecidableEq B] in
theorem potential_zero (q : X → ℝ) (a : Col B) : potential q a (fun _ => a) = 0 := by
  simp [potential,weight_zero]

theorem weighted_cauchy {P Q : X → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hp : ∀ x, 0 ≤ P x) (hr : ∀ x, 0 ≤ Q x) :
    ∑ x, q x * (√(P x)*√(Q x)) ≤
      √(∑ x, q x*P x) * √(∑ x, q x*Q x) := by
  refine le_trans (le_of_eq ?_) (sum_sqrt_mul_sqrt_le univ
    (fun x => mul_nonneg (hq x) (hp x)) (fun x => mul_nonneg (hq x) (hr x)))
  refine sum_congr rfl fun x _ => ?_
  rw [sqrt_mul (hq x),sqrt_mul (hq x)]
  linear_combination -(√(P x)*√(Q x)) * sq_sqrt (hq x)

theorem cross [Nonempty D] (h : TwoDesign q v) (hw : Wᴴ * W = 1)
    (a : Col B) (b : X → Col B) :
    ∑ x, q x * (√(weight (compression W (v x) * a)) * √(weight (a-b x))) ≤
      √(gamma B D * weight a / dim D * potential q a b) := by
  have hp := mul_nonneg (gamma_pos B D).le (weight_nonneg a)
  rw [sqrt_mul (div_nonneg hp dim_pos.le)]
  refine (weighted_cauchy h.nonneg (fun _ => weight_nonneg _) (fun _ => weight_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt (second h hw a)) (sqrt_nonneg _)

theorem difference [Nonempty D] (h : TwoDesign q v) (hw : Wᴴ * W = 1) (hz : ‖z‖ = 1)
    (a : Col B) (b : X → Col B) :
    potential q (W*a) (update W v z b) ≤
      potential q a b + ‖z-1‖^2 * (weight a / dim D) +
        2 * ‖z-1‖ * √(gamma B D * weight a / dim D * potential q a b) := by
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (cross h hw a b) (by positivity)))
  rw [← first h hw a,potential,potential,Finset.mul_sum,Finset.mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  refine (mul_le_mul_of_nonneg_left (step_bound hw (h.unit x) hz a (b x))
    (h.nonneg x)).trans_eq ?_
  ring

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
