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

public import Papers.quantum_learning_and_measurement.KerrCoordinates

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The constants of motion in ingoing coordinates
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

open MeasureTheory

/-- The two linear forms in the ingoing Kerr metric, applied to the tangent. -/
def omega1 (u : Momentum) (x : ℝ) :=
  advanceRate u x / sigma u x - spin*belt u x*(azimuthRate u x / sigma u x)
/-- `omega2` is given by `area (radius x)*(azimuthRate u x / sigma u x) - spin*(advanceRate u x /
sigma u x)`. -/
def omega2 (u : Momentum) (x : ℝ) :=
  area (radius x)*(azimuthRate u x / sigma u x) - spin*(advanceRate u x / sigma u x)
/-- `inwardRate` is given by `-Real.sqrt (factor u x)/sigma u x`. -/
def inwardRate (u : Momentum) (x : ℝ) := -Real.sqrt (factor u x)/sigma u x
/-- `energyCov` is given by `-del (radius x)/sigma u x*omega1 u x + inwardRate u x - spin*belt u
x/sigma u x*omega2 u x`. -/
def energyCov (u : Momentum) (x : ℝ) :=
  -del (radius x)/sigma u x*omega1 u x + inwardRate u x -
  spin*belt u x/sigma u x*omega2 u x
/-- `axialCov` is given by `-spin*belt u x*(-del (radius x)/sigma u x*omega1 u x + inwardRate u x)
+ area (radius x)*belt u x/sigma u x*omega2 u x`. -/
def axialCov (u : Momentum) (x : ℝ) :=
  -spin*belt u x*(-del (radius x)/sigma u x*omega1 u x + inwardRate u x) +
    area (radius x)*belt u x/sigma u x*omega2 u x

variable {u : Momentum} {x : ℝ}

theorem forms (u : Momentum) (h : x ∈ chart) :
    omega1 u x = ratio u x ∧ omega2 u x = -spin*u.e := by
  have hs := (sigma_bound u h).1
  have he := belt_swap u x
  unfold omega1 omega2 advanceRate azimuthRate
  constructor
  · field_simp
    linear_combination 100*ratio u x * he
  · field_simp
    linear_combination -100*u.e * he

theorem killing (p : Drop u) (h : x ∈ chart) :
    energyCov u x = -u.e ∧ axialCov u x = u.l ∧ 0 < omega1 u x := by
  have hs := (sigma_bound u h).1
  have hr := rationalized p h
  unfold pol at hr
  obtain ⟨f,g⟩ := forms u h
  refine ⟨?_,?_,f.symm ▸ ratio_pos p h⟩
  · unfold energyCov inwardRate
    rw [f,g]
    field_simp
    linear_combination -100*hr - 100*u.e * belt_swap u x
  · unfold axialCov inwardRate
    rw [f,g,p.axial]
    field_simp
    linear_combination 7*belt u x * hr

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
