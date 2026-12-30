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

public import Papers.quantum_learning_and_measurement.StopBridgePrescribed
public import Papers.quantum_learning_and_measurement.StopBridgePhase

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


open StopTail StopHull

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `endpoint` has type `Grid 1` in the companion construction. -/
def endpoint (m : ℕ) (hm : 0 < m) : Grid 1 where
  b j := if j = 0 then 0 else m
  origin := rfl
  step := by
    intro j hj
    have : j = 0 := by omega
    simpa [this] using hm

/-- `Block.fixed` has type `Block E` in the companion construction. -/
def Block.fixed (m : ℕ) (hm : 0 < m) (u : ℕ → Gate E) : Block E :=
  ⟨1, by decide, endpoint m hm, u⟩

/-- `Layout.fixed` is given by `.node (Block.fixed m hm u) (fun _ => T)`. -/
def Layout.fixed (m : ℕ) (hm : 0 < m) (u : ℕ → Gate E) (T : Layout E) : Layout E :=
  .node (Block.fixed m hm u) (fun _ => T)

theorem Block.fixed_total (m : ℕ) (hm : 0 < m) (u : ℕ → Gate E) (v : E) :
    (Block.fixed m hm u).total v 1 = ∑ j ∈ range m, (u j).width v := by
  rfl

theorem Layout.fixed_value (m : ℕ) (hm : 0 < m) (u : ℕ → Gate E) (T : Layout E) (v : E) :
    (Layout.fixed m hm u T).value v = (∑ j ∈ range m, (u j).width v)^2 + T.value v := by
  let b := Block.fixed m hm u
  let C := fun _ : Fin b.count => T
  let q := Layout.choice b C v
  have hq : IsLaw 1 q := Layout.chosen b C v
  have hmass : q 0 = 1 := by simpa only [sum_range_one] using hq.mass
  change (Layout.node b C).value v = _
  rw [Layout.bellman]
  change (∑ i ∈ range 1, (b.total v (i + 1) - b.total v i) * √(tail 1 q i)) ^ 2 +
    (∑ i : Fin 1, q i * T.value v) = _
  have hz : b.total v 0 = 0 := cumulative_zero b.grid _
  have he : b.total v 1 = ∑ j ∈ range m, (u j).width v := Block.fixed_total m hm u v
  simp only [sum_range_one, Fin.sum_univ_one, Fin.val_zero, hq.tail_zero, hmass,
    Real.sqrt_one, hz, he, sub_zero, mul_one, one_mul]

namespace Repeat

variable {n : ℕ}

/-- `gate` is given by `PhaseGate.gate (ContinuousLinearMap.id ℝ ℝ)`. -/
def gate := PhaseGate.gate (ContinuousLinearMap.id ℝ ℝ)
/-- `block` is given by `⟨n, hn, g, fun _ => gate⟩`. -/
def block (g : Grid n) (hn : 0 < n) : Block ℝ := ⟨n, hn, g, fun _ => gate⟩

theorem width (v : ℝ) : gate.width v = |v| := PhaseGate.width _ _

theorem total (g : Grid n) (hn : 0 < n) (i : ℕ) :
    (block g hn).total 1 i = (g.b (min i n) : ℝ) := by
  simp [Block.total, cumulative, Block.speed, block, width]

theorem response (g : Grid n) (hn : 0 < n) (q : ℕ → ℝ) :
    StopHull.response n ((block g hn).total 1) q ^ 2 = g.J q := by
  unfold StopHull.response Grid.J
  apply congrArg (· ^ 2)
  refine sum_congr rfl fun i hi => ?_
  rw [StopHull.width, total, total, min_eq_left (mem_range.mp hi),
    min_eq_left (mem_range.mp hi).le]
  rfl

theorem payoff (g : Grid n) (hn : 0 < n) (C : Fin n → Layout ℝ) (q : ℕ → ℝ) :
    (block g hn).payoff C 1 q = g.J q + ∑ i : Fin n, q i * (C i).value 1 :=
  congrArg (· + ∑ i : Fin n, q i * (C i).value 1) (response g hn q)

/-- This includes sparse endpoint grids and laws having internal or trailing zeros. -/
theorem one_block (g : Grid n) {q : ℕ → ℝ} (h : IsLaw n q) :
    IsGreatest {r : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
      Given (block g h.pos) (fun _ => .done) q P ∧
      StopFilter.information (observe 1 P) = r} (g.J q) := by
  have hm := (block g h.pos).given_optimal (fun _ => .done) 1 h
  erw [payoff g h.pos (fun _ => .done) q] at hm
  simpa [Layout.value] using hm

/-- `fixed` is given by `Layout.fixed m hm (fun _ => gate) T`. -/
def fixed (m : ℕ) (hm : 0 < m) (T : Layout ℝ) := Layout.fixed m hm (fun _ => gate) T

theorem fixed_value (m : ℕ) (hm : 0 < m) (T : Layout ℝ) :
    (fixed m hm T).value 1 = (m : ℝ)^2 + T.value 1 := by
  simp [fixed, Layout.fixed_value, width]

end Repeat

end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
