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

public import Papers.quantum_learning_and_measurement.PaperFigureScore

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Translating the 17-call bounds to the plotted histogram and percentage thresholds
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators

lemma real_div_floor (m n : ℕ) (hn : 0 < n) :
    ⌊(m:ℝ)/n⌋₊ = m/n := by
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hn]
    have h := Nat.floor_le (show (0:ℝ) ≤ (m:ℝ)/n by positivity)
    rw [le_div_iff₀ (by positivity : (0:ℝ)<n)] at h
    exact_mod_cast h
  exact Nat.le_floor Nat.cast_div_le

lemma stamp_scaled (u : ℕ) :
    stampR (scaled u) = placeN u := by
  let d := (17*mesh)*(17*mesh)
  have hd : 0 < d := by unfold d mesh; positivity
  have ht : 10000*scaled u = ((10000*u*u:ℕ):ℝ)/d := by
    unfold d scaled mesh
    push_cast
    ring
  have hk : (650*scaled u+1)/6 = ((650*u*u+d:ℕ):ℝ)/(↑(6*d:ℕ):ℝ) := by
    unfold d scaled mesh
    push_cast
    ring
  rw [stampR,testR,indexR,ht,hk,real_div_floor _ _ hd,real_div_floor _ _ (by positivity)]
  rfl

/-- `actual` is given by `fraction 16 (cuts 16 1 l)`. -/
def actual (l : List ℕ) := fraction 16 (cuts 16 1 l)
/-- `endpoint` is given by `placeN (sweep u l + e)`. -/
def endpoint (u e : ℕ) (l : List ℕ) := placeN (sweep u l + e)

theorem weighted_bounds {l : List ℕ} (hl : l ∈ runs 8 8) :
    endpoint 0 0 l ≤ stampR (actual l) ∧ stampR (actual l) ≤ endpoint 0 9 l := by
  obtain ⟨h₁,h₂⟩ := fraction_bounds hl
  have a := stampR_mono h₁
  have b := stampR_mono h₂
  rw [stamp_scaled] at a b
  exact ⟨a,b⟩

end Phase.MemorySchedule.Timing.Figure

end

end Papers.quantum_learning_and_measurement
