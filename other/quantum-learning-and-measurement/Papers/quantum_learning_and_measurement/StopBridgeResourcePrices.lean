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

public import Papers.quantum_learning_and_measurement.StopBridgeAdaptiveDefect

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

/-- `linear` is given by `d / ε`. -/
def linear (d ε : ℝ) := d / ε

/-- `quadratic` is given by `d / (ε^2 * (1+S/d))`. -/
def quadratic (d S ε : ℝ) := d / (ε^2 * (1+S/d))

/-- `cost` is given by `max (linear d ε) (quadratic d S ε)`. -/
def cost (d S ε : ℝ) := max (linear d ε) (quadratic d S ε)

/-- `score` is given by `min (n*ε/d) (n*ε^2/d * (1+S/d))`. -/
def score (d S ε n : ℝ) := min (n*ε/d) (n*ε^2/d * (1+S/d))

/-- `constant` is given by `5400 * exp 1`. -/
def constant := 5400 * exp 1

theorem constant_pos : 0 < constant := by unfold constant;positivity

theorem twelve_pi : 12 * π ≤ constant := by
  rw [constant]
  linarith [pi_lt_four,exp_pos 1,add_one_le_exp 1]

theorem linear_pos (hd : 0 < d) (he : 0 < ε) : 0 < linear d ε := div_pos hd he

theorem quadratic_pos (hd : 0 < d) (hs : 0 ≤ S) (he : 0 < ε) :
    0 < quadratic d S ε := by unfold quadratic;positivity

theorem cost_pos (d : ℝ) (hd : 0 < d) (he : 0 < ε) (S : ℝ) :
    0 < cost d S ε := (linear_pos hd he).trans_le (le_max_left _ _)

theorem score_nonneg (hd : 0 < d) (he : 0 < ε) (hs : 0 ≤ S) (hn : 0 ≤ c) :
    0 ≤ score d S ε c := by unfold score;positivity

theorem large (hd : 0 < d) (hs : 0 ≤ S) (he : 1 / 2 ≤ ε) :
    quadratic d S ε ≤ 2 * linear d ε := by
  have he' : 0 < ε := by linarith
  have hd' : 0 < 1+S/d := by positivity
  rw [quadratic,linear,div_le_iff₀ (by positivity)]
  calc
    _ ≤ d * (2*ε) := le_mul_of_one_le_right hd.le (by linarith)
    _ ≤ d * (2*ε) * (1+S/d) := le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity))
    _ = _ := by field_simp

theorem small (D : Type) [Fintype D] [Nonempty D] (hs : 0 ≤ S) (he : 0 < ε)
    (hh : p ≤ rate D S ε * c) : quadratic (dim D) S ε * p ≤ constant * c := by
  have hd := dim_pos (n:=D)
  have ht := quadratic_pos hd hs he
  refine (mul_le_mul_of_nonneg_left hh ht.le).trans_eq ?_
  have hd' : 0 < 1 + S / dim D := by positivity
  rw [rate_eq,quadratic,constant]
  field_simp

end Resources
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
