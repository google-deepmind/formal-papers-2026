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

public import Papers.quantum_learning_and_measurement.KerrHorizon

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two remaining coordinate functions in the ingoing Kerr chart
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

open MeasureTheory

/-- `belt` is given by `Real.cos (latitude u x)^2`. -/
def belt (u : Momentum) (x : ℝ) := Real.cos (latitude u x)^2
/-- `advanceRate` is given by `area (radius x)*ratio u x - spin^2*u.e*belt u x`. -/
def advanceRate (u : Momentum) (x : ℝ) :=
  area (radius x)*ratio u x - spin^2*u.e*belt u x
/-- `azimuthRate` is given by `spin*ratio u x-spin*u.e`. -/
def azimuthRate (u : Momentum) (x : ℝ) := spin*ratio u x-spin*u.e
/-- `traceAt` is given by `primitive (fun x => g x*minoRate u x) (distanceAt u t)`. -/
def traceAt (u : Momentum) (g : ℝ → ℝ) (t : ℝ) :=
  primitive (fun x => g x*minoRate u x) (distanceAt u t)
/-- `advanced` is given by `traceAt u (advanceRate u)`. -/
def advanced (u : Momentum) := traceAt u (advanceRate u)
/-- `azimuth` is given by `traceAt u (azimuthRate u)`. -/
def azimuth (u : Momentum) := traceAt u (azimuthRate u)

variable {u : Momentum} {t x : ℝ}

theorem belt_swap (u : Momentum) (x : ℝ) :
    area (radius x) - spin^2*belt u x = sigma u x := by
  unfold area sigma belt
  linear_combination -spin^2 * Real.sin_sq_add_cos_sq (latitude u x)

theorem advance_cont (p : Drop u) : ContinuousOn (advanceRate u) chart := by
  have h : Continuous (fun x => area (radius x)) := by unfold area radius; fun_prop
  have c := (Real.continuous_cos.comp_continuousOn (latitude_cont p)).pow 2
  exact (h.continuousOn.mul (ratio_cont p)).sub (continuousOn_const.mul c)

theorem azimuth_cont (p : Drop u) : ContinuousOn (azimuthRate u) chart :=
  (continuousOn_const.mul (ratio_cont p)).sub continuousOn_const

theorem trace_rate (p : Drop u) (h : t ∈ Icc 0 (interiorTime u))
    {g : ℝ → ℝ} (hc : ContinuousOn g chart) :
    HasDerivAt (traceAt u g) (g (distanceAt u t)/sigma u (distanceAt u t)) t :=
  drop_chain p h (primitive_rate chart_domain (hc.mul (mino_reg p).cont)
    (inverse_distance p h).1)

theorem coordinates (p : Drop u) (h : t ∈ Icc 0 (interiorTime u)) :
    HasDerivAt (advanced u) (advanceRate u (distanceAt u t)/sigma u (distanceAt u t)) t ∧
    HasDerivAt (azimuth u) (azimuthRate u (distanceAt u t)/sigma u (distanceAt u t)) t :=
  ⟨trace_rate p h (advance_cont p),trace_rate p h (azimuth_cont p)⟩

theorem at_collision (p : Drop u) : advanced u 0 = 0 ∧ azimuth u 0 = 0 := by
  simp only [advanced,azimuth,traceAt,distance_initial p,prim_zero,and_self]

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
