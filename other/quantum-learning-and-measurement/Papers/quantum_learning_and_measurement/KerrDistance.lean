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

public import Papers.quantum_learning_and_measurement.KerrProper

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Proper time extends to a radius strictly inside the horizon
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

open MeasureTheory

/-- `beyond` is given by `start - 1.65`. -/
def beyond := start - 1.65
/-- `interiorTime` is given by `proper u beyond`. -/
def interiorTime (u : Momentum) := proper u beyond
/-- `plungeR` is given by `radius (distanceAt u t)`. -/
def plungeR (u : Momentum) (t : ℝ) := radius (distanceAt u t)
/-- `plungeV` is given by `-(properRate u (distanceAt u t))⁻¹`. -/
def plungeV (u : Momentum) (t : ℝ) := -(properRate u (distanceAt u t))⁻¹
/-- `plungeAngle` is given by `latitude u (distanceAt u t)`. -/
def plungeAngle (u : Momentum) (t : ℝ) := latitude u (distanceAt u t)

variable {u : Momentum} {t : ℝ}

theorem inner_radius : atH < beyond ∧ beyond ∈ chart ∧ radius beyond = 1.65 := by
  have h : 1.65 < horizon spin := by
    unfold horizon
    have h₁ := Real.sq_sqrt (show 0 ≤ 1-spin^2 by norm_num [spin])
    have h₂ := Real.sqrt_nonneg (1-spin^2)
    unfold spin at *
    nlinarith
  unfold atH beyond
  exact ⟨sub_lt_sub_left h _,by norm_num [chart,start],by unfold radius; ring⟩

theorem time_order (p : Drop u) :
    0 < proper u atH ∧ proper u atH < interiorTime u :=
  ⟨(tau_horizon p).1,primitive_strict (proper_reg p) horizon_interior.2.1
    inner_radius.2.1 inner_radius.1⟩

theorem inverse_distance (p : Drop u) (ht : t ∈ Icc 0 (interiorTime u)) :
    distanceAt u t ∈ chart ∧ proper u (distanceAt u t) = t ∧
    HasDerivAt (distanceAt u) (properRate u (distanceAt u t))⁻¹ t := by
  have hh := proper_reg p
  have ht' : t ∈ Icc (primitive (properRate u) 0) (primitive (properRate u) beyond) := by
    rw [prim_zero]
    exact ht
  have h := solve_range hh chart_domain.zero inner_radius.2.1
    (horizon_interior.1.trans inner_radius.1).le ht'
  have hd := solve_rate hh h.2.1
  rw [h.2.2] at hd
  exact ⟨h.2.1,h.2.2,hd⟩

theorem distance_initial (p : Drop u) : distanceAt u 0 = 0 := solve_zero (proper_reg p)

theorem radial_times (p : Drop u) :
    plungeR u 0 = start ∧ plungeR u (proper u atH) = horizon spin ∧
    plungeR u (interiorTime u) = 1.65 := by
  have h := proper_reg p
  refine ⟨?_,?_,?_⟩
  · simp [plungeR,distance_initial p,radius]
  · unfold plungeR proper distanceAt
    rw [solve_at h horizon_interior.2.1,horizon_interior.2.2]
  · unfold plungeR interiorTime proper distanceAt
    rw [solve_at h inner_radius.2.1,inner_radius.2.2]

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
