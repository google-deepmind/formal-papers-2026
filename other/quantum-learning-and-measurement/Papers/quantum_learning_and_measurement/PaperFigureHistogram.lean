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

public import Papers.quantum_learning_and_measurement.PaperFigureValues
public import Papers.quantum_learning_and_measurement.PaperFigureColumns

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The real intervals and counts of all 26 bars in Figure 3a
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators

theorem plot_histogram :
    (List.range 26).map (fun i => atIndex plotValues (24+i)) =
      [0,0,11,402,1659,2575,2577,1884,1335,947,488,394,250,101,66,97,27,16,8,25,2,1,1,2,2,0] := by
  have h : plotValues.length < 65536 := by rw [length_plot]; decide
  have hv := plot_counts.2.2.2.2
  simp_rw [index_digit h,hv]
  decide +kernel

theorem bin_interval (i : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    indexR x = 24+i ↔ (143+6*(i:ℝ))/650 ≤ x ∧ x < (149+6*(i:ℝ))/650 := by
  have hp : 0 ≤ (650*x+1)/6 := by positivity
  constructor
  · intro he
    have h₁ := Nat.floor_le hp
    have h₂ := Nat.lt_floor_add_one ((650*x+1)/6)
    unfold indexR at he
    rw [he] at h₁ h₂
    push_cast at h₁ h₂
    constructor <;> linarith only [h₁,h₂]
  rintro ⟨h₁,h₂⟩
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.floor_lt hp).mpr
    push_cast
    linarith only [h₂]
  apply Nat.le_floor
  push_cast
  linarith only [h₁]

lemma value_nonnegative {x : ℝ} (h : x ∈ plotValues) : 0 ≤ x := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hu
  exact le_trans (sq_nonneg _) (fraction_bounds hl).1

/-- `histogramBin` is given by `(l.filter fun x => decide ((143+6*(i:ℝ))/650 ≤ x ∧ x <
(149+6*(i:ℝ))/650)).length`. -/
def histogramBin (l : List ℝ) (i : ℕ) :=
  (l.filter fun x => decide ((143+6*(i:ℝ))/650 ≤ x ∧ x < (149+6*(i:ℝ))/650)).length

theorem histogramBin_eq (i : ℕ) :
    histogramBin plotValues i = atIndex plotValues (24+i) := by
  unfold histogramBin atIndex
  congr 1
  apply List.filter_congr
  intro x hx
  simp only [bin_interval i x (value_nonnegative hx)]

theorem figure_three_a :
    (List.range 26).map (histogramBin plotValues) =
      [0,0,11,402,1659,2575,2577,1884,1335,947,488,394,250,101,66,97,27,16,8,25,2,1,1,2,2,0] := by
  rw [funext histogramBin_eq]
  exact plot_histogram

end Phase.MemorySchedule.Timing.Figure

end

end Papers.quantum_learning_and_measurement
