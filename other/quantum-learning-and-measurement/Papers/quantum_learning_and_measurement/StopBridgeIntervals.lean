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

public import Papers.quantum_learning_and_measurement.StopBridgeWiring
public import Papers.quantum_learning_and_measurement.StopBridgeJet

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Controlled calls between successive permitted endpoints

The control pair depends on the gate, and the gate dimension may change
at each step. The live state is always a two-dimensional density matrix.
All assignments are used for normalization. Along the actual sensor path
the exact derivative increment is a sum of pair responses.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

namespace Block
open Qubit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (b : Block E)

/-- Abbreviation for `∀ j, (b.gates j).Pair`. -/
abbrev Controls := ∀ j, (b.gates j).Pair
/-- Abbreviation for `Data b.space → Mat Bool`. -/
abbrev StateMap := Data b.space → Mat Bool

/-- `run` in controlled calls between successive permitted endpoints. -/
def run (u : b.Controls) (F : b.StateMap) (j : ℕ) : ℕ → b.StateMap
  | 0 => F
  | k + 1 => fun X => (b.gates (j+k)).step (u (j+k)) (run u F j k X) (X (j+k))

/-- `interval` is given by `b.run u F (b.grid.b i) (b.grid.b (i+1) - b.grid.b i)`. -/
def interval (u : b.Controls) (F : b.StateMap) (i : ℕ) :=
  b.run u F (b.grid.b i) (b.grid.b (i+1) - b.grid.b i)

variable {F : b.StateMap} {j : ℕ} (u : b.Controls)

theorem run_realizes (h : Realizes j F) (k : ℕ) : Realizes (j+k) (b.run u F j k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [run,← Nat.add_assoc]
    have he := ih.append ((b.gates (j+k)).circuit (u (j+k)))
    simp only [Gate.circuit_eq] at he
    exact he

theorem interval_realizes (hi : j < b.count) (h : Realizes (b.grid.b j) F) :
    Realizes (b.grid.b (j+1)) (b.interval u F j) := by
  have he := b.run_realizes u h (b.grid.b (j+1) - b.grid.b j)
  rw [Nat.add_sub_of_le (b.grid.step j hi).le] at he
  exact he

theorem run_trace (F : b.StateMap) (j k : ℕ) {X : Data b.space}
    (hx : ∀ i, proc (b.slice i) (X i)) :
    (b.run u F j k X).trace = (F X).trace := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run,Gate.step_trace _ _ _ (hx _),ih]

theorem interval_trace (F : b.StateMap) (j : ℕ) {X : Data b.space}
    (hx : ∀ i, proc (b.slice i) (X i)) :
    (b.interval u F j X).trace = (F X).trace :=
  b.run_trace u F _ _ hx

variable [FiniteDimensional ℝ E]

/-- `rate` is given by `(b.gates j).gain (u j)`. -/
def rate (j : ℕ) : E →L[ℝ] ℝ := (b.gates j).gain (u j)

/-- `response` is given by `∑ j ∈ Ico (b.grid.b i) (b.grid.b (i+1)), b.rate u j`. -/
def response (i : ℕ) : E →L[ℝ] ℝ :=
  ∑ j ∈ Ico (b.grid.b i) (b.grid.b (i+1)), b.rate u j

theorem response_at (i : ℕ) (v : E) : b.response u i v =
    ∑ j ∈ Ico (b.grid.b i) (b.grid.b (i+1)), b.rate u j v := by simp [response]

theorem run_deriv {p d : ℝ} {v : E} (h : Jet (fun t => F (b.input v t)) p d) (j k : ℕ) :
    Jet (fun t => b.run u F j k (b.input v t)) p
      (d + p * ∑ i ∈ Ico j (j+k), b.rate u i v) := by
  induction k with
  | zero => simpa only [Nat.add_zero,Ico_self,sum_empty,mul_zero,add_zero,run] using h
  | succ k ih =>
    rw [← Nat.add_assoc,sum_Ico_succ_top (Nat.le_add_right _ _),mul_add,← add_assoc]
    exact ih.through (b.gates (j+k)) (u (j+k)) v

theorem interval_deriv {p d : ℝ} {v : E} (h : Jet (fun t => F (b.input v t)) p d)
    (hi : j < b.count) :
    Jet (fun t => b.interval u F j (b.input v t)) p (d + p * b.response u j v) := by
  have he := b.run_deriv u h (b.grid.b j) (b.grid.b (j+1) - b.grid.b j)
  rw [Nat.add_sub_of_le (b.grid.step j hi).le] at he
  simpa only [interval,response_at] using he

theorem response_bound (v : E) (hi : j < b.count) :
    |b.response u j v| ≤ StopHull.width (b.total v) j := by
  rw [response_at,total,StopHull.grouped_width b.grid _ hi]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (b.gates i).gain_abs (u i) v)

theorem extreme_controls (v : E) : ∃ u : b.Controls, ∀ j < b.count,
    b.response u j v = StopHull.width (b.total v) j := by
  choose w hw using fun i => (b.gates i).extremes v
  refine ⟨w,fun j hj => ?_⟩
  rw [response_at,total,StopHull.grouped_width b.grid _ hj]
  exact sum_congr rfl fun i _ => hw i


end Block
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
