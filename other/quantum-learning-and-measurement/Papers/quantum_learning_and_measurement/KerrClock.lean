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

public import Papers.quantum_learning_and_measurement.KerrLapse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Inversion and the speed of the inward radial coordinate
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology


/-- `elapsed` is given by `primitive (lapse a R e l q z)`. -/
def elapsed (a R e l q : ℝ) (z : ℝ → ℝ) := primitive (lapse a R e l q z)
/-- `arrival` is given by `elapsed a R e l q z (length a R)`. -/
def arrival (a R e l q : ℝ) (z : ℝ → ℝ) := elapsed a R e l q z (length a R)
/-- `path` is given by `solve s (lapse a R e l q z)`. -/
def path (s : Set ℝ) (a R e l q : ℝ) (z : ℝ → ℝ) := solve s (lapse a R e l q z)
/-- `position` is given by `R - path s a R e l q z t`. -/
def position (s : Set ℝ) (a R e l q : ℝ) (z : ℝ → ℝ) (t : ℝ) :=
  R - path s a R e l q z t
/-- `speed` is given by `-(lapse a R e l q z (path s a R e l q z t))⁻¹`. -/
def speed (s : Set ℝ) (a R e l q : ℝ) (z : ℝ → ℝ) (t : ℝ) :=
  -(lapse a R e l q z (path s a R e l q z t))⁻¹
variable {a R e l q x t : ℝ} {s : Set ℝ} {z : ℝ → ℝ}

theorem arrival_pos (p : Permit a R e l q) (d : Interval a R e l q s)
    (c : ContinuousOn z s) : 0 < arrival a R e l q z := by
  have h := primitive_strict (lapse_ok d c) d.zero d.last (length_pos p)
  rw [prim_zero] at h
  exact h

theorem clock (p : Permit a R e l q) (d : Interval a R e l q s)
    (c : ContinuousOn z s) (ht : t ∈ Icc 0 (arrival a R e l q z)) :
    path s a R e l q z t ∈ Icc 0 (length a R) ∧ path s a R e l q z t ∈ s ∧
    elapsed a R e l q z (path s a R e l q z t) = t :=
  solve_range (lapse_ok d c) d.zero d.last (length_pos p).le (by rw [prim_zero]; exact ht)

theorem at_distance (d : Interval a R e l q s) (c : ContinuousOn z s) (hx : x ∈ s) :
    path s a R e l q z (elapsed a R e l q z x) = x := solve_at (lapse_ok d c) hx

theorem clock_deriv (d : Interval a R e l q s) (c : ContinuousOn z s)
    (hx : path s a R e l q z t ∈ s) (g : elapsed a R e l q z (path s a R e l q z t) = t) :
    HasDerivAt (path s a R e l q z) (lapse a R e l q z (path s a R e l q z t))⁻¹ t := by
  have h := solve_rate (lapse_ok d c) hx
  unfold elapsed at g
  rwa [g] at h

theorem radial_deriv (p : Permit a R e l q) (d : Interval a R e l q s)
    (c : ContinuousOn z s) (ht : t ∈ Icc 0 (arrival a R e l q z)) :
    HasDerivAt (position s a R e l q z) (speed s a R e l q z t) t := by
  obtain ⟨_,hx,g⟩ := clock p d c ht
  exact (clock_deriv d c hx g).const_sub R

end QuantumLearning.Tidal.Flow.Infall


end

end Papers.quantum_learning_and_measurement
