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

public import Papers.quantum_learning_and_measurement.KerrKilling

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Unit timelike normalization along the complete ingoing path
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

open MeasureTheory

/-- `metricSq` is given by `-del (radius x)/sigma u x * (omega1 u x)^2 + 2*inwardRate u x*omega1 u
x + sigma u x * (angular u x / sigma u x)^2 + belt u x/sigma u x * (omega2 u x)^2`. -/
def metricSq (u : Momentum) (x : ℝ) :=
  -del (radius x)/sigma u x * (omega1 u x)^2 + 2*inwardRate u x*omega1 u x +
    sigma u x * (angular u x / sigma u x)^2 + belt u x/sigma u x * (omega2 u x)^2

variable {u : Momentum} {x : ℝ}

theorem radial_balance (p : Drop u) (h : x ∈ chart) :
    -del (radius x)*ratio u x^2 - 2*Real.sqrt (factor u x)*ratio u x = -term u x := by
  linear_combination -ratio u x * rationalized p h - regular_product p h

theorem angular_balance (p : Drop u) (h : x ∈ chart) :
    angular u x^2 + belt u x*(-spin*u.e)^2 = term u x - sigma u x := by
  rw [angular_identity p h]
  unfold flatten term sigma belt
  linear_combination spin^2*u.e^2 * Real.sin_sq_add_cos_sq (latitude u x)

theorem unit_time (p : Drop u) (h : x ∈ chart) :
    metricSq u x = -1 := by
  have hs := (sigma_bound u h).1
  have hm : sigma u x * metricSq u x =
      -del (radius x)*(omega1 u x)^2 - 2*Real.sqrt (factor u x)*omega1 u x +
      (angular u x^2 + belt u x*(omega2 u x)^2) := by
    unfold metricSq inwardRate
    field_simp
    ring
  rw [(forms u h).1,(forms u h).2,radial_balance p h,angular_balance p h] at hm
  apply mul_left_cancel₀ hs.ne'
  linarith only [hm]

theorem measured_radial (p : Drop u) {t : ℝ} (h : t ∈ Icc 0 (interiorTime u)) :
    plungeV u t = inwardRate u (distanceAt u t) := by
  unfold plungeV inwardRate
  rw [proper_inverse p (inverse_distance p h).1,neg_div]

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
