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

public import Papers.quantum_learning_and_measurement.StopBridgeResourcePrices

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
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
namespace Resources
variable {d p : ℝ}

theorem twice : 2 * (12*π) ≤ constant := by
  rw [constant]
  linarith [pi_lt_four,add_one_le_exp 1]

theorem combine (D : Type) [Fintype D] [Nonempty D] (hs : 0 ≤ S) (he : 0 < ε)
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hl : linear (dim D) ε * p ≤ 12 * π * c)
    (hq : ε ≤ 1 / 2 → p ≤ rate D S ε * c) :
    cost (dim D) S ε * p ≤ constant * c := by
  rw [cost,max_mul_of_nonneg _ _ hp]
  refine max_le (hl.trans (mul_le_mul_of_nonneg_right twelve_pi hc)) ?_
  rcases le_total ε (1/2) with h | h
  · exact small D hs he (hq h)
  refine (mul_le_mul_of_nonneg_right (large dim_pos hs h) hp).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hl (by norm_num)).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right twice hc)

theorem dual (hd : 0 < d) (he : 0 < ε) (hs : 0 ≤ S) (hp : 0 ≤ p)
    (h : cost d S ε * p ≤ constant * c) :
    p ≤ constant * score d S ε c := by
  have hl := (mul_le_mul_of_nonneg_right (le_max_left (linear d ε) (quadratic d S ε)) hp).trans h
  have hq := (mul_le_mul_of_nonneg_right (le_max_right (linear d ε) (quadratic d S ε)) hp).trans h
  have hf : 0 < 1+S/d := by positivity
  rw [score,mul_min_of_nonneg _ _ constant_pos.le]
  refine le_min ?_ ?_
  · rw [linear] at hl
    field_simp at hl ⊢
    linarith
  · rw [quadratic] at hq
    field_simp at hq ⊢
    linarith

theorem score_positive (hd : 0 < d) (he : 0 < ε) (hs : 0 ≤ S) (hn : 0 < c) :
    0 < score d S ε c := by unfold score;positivity

theorem as_written (d S ε c : ℝ) : score d S ε c =
    min (c*ε/d) (c*ε^2*(1+S/d)/d) := by
  rw [score]
  congr 1
  ring

end Resources
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
