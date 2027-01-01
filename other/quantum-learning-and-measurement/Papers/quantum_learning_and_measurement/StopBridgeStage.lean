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

public import Papers.quantum_learning_and_measurement.StopBridgePilot
public import Papers.quantum_learning_and_measurement.StopBridgeInventory
public import Papers.quantum_learning_and_measurement.ResetBridgeInventoryLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}

open ResetInventory
variable {s : Schedule}


/-- `sampleCount` is given by `⌈(m:ℝ)/(2*Real.log m ^ 3)⌉₊`. -/
def sampleCount (m : ℕ) := ⌈(m:ℝ)/(2*Real.log m ^ 3)⌉₊
/-- `singles` is given by `2 * sampleCount m`. -/
def singles (m : ℕ) := 2 * sampleCount m
/-- `tolerance` is given by `16 * Real.log m ^ 2 / Real.sqrt m`. -/
def tolerance (m : ℕ) := 16 * Real.log m ^ 2 / Real.sqrt m
/-- `radius` is given by `8 * tolerance m`. -/
def radius (m : ℕ) := 8 * tolerance m
/-- `pilotCost` is given by `4 / (m:ℝ)^4`. -/
def pilotCost (m : ℕ) := 4 / (m:ℝ)^4

/-- Fields of `Stage` for the companion construction: `estimates`, `large`, `logs`, `low`, `high`.
-/
structure Stage (m : ℕ) (s : Schedule) : Prop where
  /-- `Stage.estimates` has type `Estimates m s`. -/
  estimates : Estimates m s
  /-- `Stage.large` has type `20 ≤ m`. -/
  large : 20 ≤ m
  /-- `Stage.logs` has type `100 ≤ Real.log m`. -/
  logs : 100 ≤ Real.log m
  /-- `Stage.low` has type `Real.log m / 8 ≤ s.H`. -/
  low : Real.log m / 8 ≤ s.H
  /-- `Stage.high` has type `s.H ≤ Real.log m`. -/
  high : s.H ≤ Real.log m

theorem stages (S : Sequence) : ∀ᶠ m in atTop, Stage m (S.schedule m) := by
  filter_upwards [S.estimates,eventually_ge_atTop 20,log_limit.eventually_ge_atTop 100,
    S.asymptotic.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/8 < 1/4)),
    S.asymptotic.eventually (gt_mem_nhds (by norm_num : (1:ℝ)/4 < 1))]
    with m hs hm hl hd hu
  have hp : 0 < Real.log m := by linarith
  refine ⟨hs,hm,hl,?_,?_⟩
  · have hh := (lt_div_iff₀ hp).mp (show 1 / 8 < (S.schedule m).H / Real.log m from hd)
    linarith
  have hh := (div_lt_iff₀ hp).mp (show (S.schedule m).H / Real.log m < 1 from hu)
  linarith

namespace Stage
variable (h : Stage m s)
include h

theorem pos : 0 < m := lt_of_lt_of_le (by decide) h.large
theorem real_pos : (0:ℝ) < m := Nat.cast_pos.mpr h.pos
theorem log_pos : 0 < Real.log m := lt_of_lt_of_le (by norm_num) h.logs
theorem L_pos : 0 < length m := h.estimates.length_pos
theorem n_pos : 0 < attempts m := by have := h.large; unfold attempts; omega
theorem H_ge : 1 ≤ s.H := by linarith [h.logs,h.low]

theorem width_bound : length m * Real.log m ^ 6 ≤ Real.sqrt m := by
  have hp := h.log_pos
  exact (le_div_iff₀ (by positivity : 0 < Real.log m ^ 6)).mp (Nat.floor_le (by positivity))

theorem sqrt_bound : Real.log m ^ 6 ≤ Real.sqrt m := by
  have hl : (1:ℝ) ≤ length m := by exact_mod_cast h.L_pos
  exact (le_mul_of_one_le_left (by positivity) hl).trans h.width_bound

theorem sample : 0 < sampleCount m := by
  have := h.log_pos
  have := h.real_pos
  exact Nat.ceil_pos.mpr (by positivity)

theorem enough : singles m ≤ spare m s := by
  have hm : (20:ℝ) ≤ m := by exact_mod_cast h.large
  have hl : 10 ≤ Real.log m := by linarith [h.logs]
  have hh := pow_le_pow_left₀ (by norm_num) hl 3
  have hp := h.log_pos
  have hz := h.real_pos
  have ht : (m:ℝ)/(2*Real.log m ^ 3) ≤ (m:ℝ)/20 := by
    exact div_le_div_of_nonneg_left hz.le (by norm_num) (by linarith)
  have hn : (sampleCount m:ℝ) ≤ (m:ℝ)/(2*Real.log m ^ 3) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hv : (m:ℝ) ≤ 3 * spare m s := by exact_mod_cast (h.estimates.filler hl).2
  have hh' : 2 * (sampleCount m:ℝ) ≤ spare m s := by linarith
  exact_mod_cast hh'

end Stage
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
