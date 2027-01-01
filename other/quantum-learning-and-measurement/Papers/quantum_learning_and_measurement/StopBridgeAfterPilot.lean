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

public import Papers.quantum_learning_and_measurement.StopBridgeWithPilot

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


/-- `full` is given by `inventory m s`. -/
def full (m : ℕ) (s : Schedule) : Multiset ℕ := inventory m s
/-- `reserveStock` is given by `(Deck.blocks q).map s.duration`. -/
def reserveStock (s : Schedule) (q : Fin s.R → ℕ) : Multiset ℕ :=
  (Deck.blocks q).map s.duration
/-- `remaining` is given by `reserveStock s (supply m s) + Multiset.replicate (spare m s - singles
m) 1`. -/
def remaining (m : ℕ) (s : Schedule) :=
  reserveStock s (supply m s) + Multiset.replicate (spare m s - singles m) 1

theorem full_pos (m : ℕ) (s : Schedule) : Positive (full m s) :=
  fun i hi => inventory_positive m s i (Multiset.mem_coe.mp hi)

theorem full_energy (m : ℕ) (s : Schedule) : energy (full m s) = W m s := by
  rw [← inventory_squares,full,Prices.energy,Multiset.map_coe,Multiset.sum_coe,squares]
  push_cast
  simp [List.map_map,Function.comp_def]

theorem reserve_pos (s : Schedule) (q : Fin s.R → ℕ) : Positive (reserveStock s q) := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hi)
  exact Nat.zero_lt_of_lt (s.grid.step _ j.isLt)

theorem remaining_pos (m : ℕ) (s : Schedule) : Positive (remaining m s) := by
  intro i hi
  rcases Multiset.mem_add.mp hi with hh | hh
  · exact reserve_pos _ _ _ hh
  rw [(Multiset.mem_replicate.mp hh).2]
  decide

theorem add_energy (B C : Multiset ℕ) : energy (B+C) = energy B + energy C := by
  rw [Prices.energy,Prices.energy,Prices.energy,Multiset.map_add,Multiset.sum_add]

theorem single_energy (k : ℕ) : energy (Multiset.replicate k 1) = k := by
  simp [Prices.energy,Multiset.map_replicate]

theorem full_split (m : ℕ) (s : Schedule) :
    full m s = reserveStock s (supply m s) + Multiset.replicate (spare m s) 1 := by
  rw [full,inventory,← Multiset.coe_add,Multiset.coe_replicate]
  rfl

namespace Stage
variable (h : Stage m s)
include h

theorem full_budget : (full m s).sum = m := by
  rw [full,Multiset.sum_coe,inventory_sum,(h.estimates.filler (by linarith [h.logs])).1]

theorem full_limit : Cap (full m s) (length m) := by
  intro i hi
  rw [full_split] at hi
  rcases Multiset.mem_add.mp hi with hh | hh
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hh)
    exact (s.endpoint_le j.isLt).trans_eq h.estimates.last
  rw [(Multiset.mem_replicate.mp hh).2]
  exact h.L_pos

theorem decompose : full m s = Multiset.replicate (singles m) 1 + remaining m s := by
  rw [full_split,remaining,add_left_comm,← Multiset.replicate_add,Nat.add_sub_of_le h.enough]

theorem rest_limit : Cap (remaining m s) (length m) := by
  intro i hi
  apply h.full_limit
  rw [h.decompose]
  exact Multiset.mem_add.mpr (.inr hi)

theorem rest_energy : energy (remaining m s) = (W m s:ℝ) - singles m := by
  rw [← full_energy,h.decompose,add_energy,single_energy,add_sub_cancel_left]

theorem residual : 0 < energy (remaining m s) := by
  have hn := (h.estimates.W_estimate (by linarith [h.logs])).1
  have hu : (singles m:ℝ) ≤ m := by
    exact_mod_cast h.enough.trans (show spare m s ≤ m from Nat.sub_le _ _)
  have hh : 10 ≤ s.H := by linarith [h.logs,h.low]
  have hp : (0:ℝ) < attempts m := Nat.cast_pos.mpr h.n_pos
  rw [h.rest_energy]
  linarith only [hu,attempts_lower h.large,hn,mul_le_mul_of_nonneg_left hh hp.le,hp]

end Stage
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
