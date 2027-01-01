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

public import Papers.quantum_learning_and_measurement.KerrReflection
public import Papers.quantum_learning_and_measurement.KerrSpeed

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two returning controls and a pair of constructed timelike plunges
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

open MeasureTheory

/-- At a given proper time the four coordinate derivatives, the mass shell,
the time orientation and all three first integrals. -/
def Equations (u : Momentum) (t : ℝ) : Prop :=
  let x := distanceAt u t
  x ∈ chart ∧ 0 < sigma u x ∧ 0 < Real.cos (plungeAngle u t) ∧
  HasDerivAt (advanced u) (advanceRate u x / sigma u x) t ∧
  HasDerivAt (azimuth u) (azimuthRate u x / sigma u x) t ∧
  HasDerivAt (plungeR u) (inwardRate u x) t ∧
  HasDerivAt (plungeAngle u) (angular u x / sigma u x) t ∧
  metricSq u x = -1 ∧ 0 < omega1 u x ∧ energyCov u x = -u.e ∧ axialCov u x = u.l ∧
  angular u x^2 + spin^2*(1-u.e^2) * Real.sin (plungeAngle u t)^2 = carter u ∧
  sigma u x * inwardRate u x = -Real.sqrt (factor u x) ∧ 0 < factor u x

theorem solved {u : Momentum} (p : Drop u) {t : ℝ} (h : t ∈ Icc 0 (interiorTime u)) :
    Equations u t := by
  have hx := (inverse_distance p h).1
  obtain ⟨d,e⟩ := coordinates p h
  obtain ⟨f,_,g⟩ := radial_plunge p h
  rw [measured_radial p h] at f g
  obtain ⟨a,b⟩ := angular_plunge p h
  obtain ⟨i,j,k⟩ := killing p hx
  exact ⟨hx,(sigma_bound u hx).1,(avoids_axis p hx).2,d,e,f,a,unit_time p hx,k,i,j,
    by linarith only [b],g,factor_pos p hx⟩

/-- `Plunges` has type `Prop` in two returning controls and a pair of constructed timelike
plunges. -/
def Plunges (u : Momentum) : Prop :=
  Falls u ∧ advanced u 0 = 0 ∧ azimuth u 0 = 0 ∧ plungeR u 0 = start ∧
  plungeV u 0 = radialSpeed u ∧ plungeAngle u 0 = 0 ∧ HasDerivAt (plungeAngle u) (u.z/start) 0 ∧
  (∀ t ∈ Icc 0 (interiorTime u), Equations u t) ∧
  Passes spin start (plungeR u) (plungeV u) ∧
  0 < proper u atH ∧ proper u atH < interiorTime u ∧
  plungeR u (proper u atH) = horizon spin ∧ plungeR u (interiorTime u) = 1.65

theorem plunges {u : Momentum} (p : Drop u) : Plunges u := by
  obtain ⟨a,b,c,d,e,f⟩ := solution p
  exact ⟨p.state,(at_collision p).1,(at_collision p).2,a,b,c,d,fun _ ht => solved p ht,e,
    (time_order p).1,(time_order p).2,(radial_times p).2.1,f⟩

/-- `Returns` has type `Prop` in two returning controls and a pair of constructed timelike
plunges. -/
def Returns (l : ℝ) : Prop :=
  Falls (source l) ∧ pathAt l 0 = start ∧ rateAt l 0 = radialSpeed (source l) ∧
  0 < clock l 0 ∧ clock l 0 < clock l (extent l) ∧ pathAt l (clock l 0) = turn l ∧
  pathAt l (clock l (extent l)) = start ∧
  rateAt l 0 < 0 ∧ rateAt l (clock l 0) = 0 ∧ 0 < rateAt l (clock l (extent l)) ∧
  ∀ t ∈ Icc 0 (clock l (extent l)), HasDerivAt (pathAt l) (rateAt l t) t ∧
    (pathAt l t ^ 2)^2 * (rateAt l t)^2 = radial spin 1 l 0 (pathAt l t) ∧
    horizon spin < pathAt l t

theorem control {l : ℝ} (h : incoming l) : Returns l := by
  obtain ⟨a,b,c,d,e,f,g,i⟩ := returns h
  exact ⟨incoming_state h,c,(same_momentum h).2,a,b,d,e,f,g,i,fun _ ht => paths h ht⟩

/-- The interaction is specified at the common event. -/
theorem two_outcomes {b m : ℝ} (h : smallKick b) (hm : 0 < m) :
    Returns 6 ∧ Returns (-6) ∧ Plunges merged ∧ 0 < mass m b ∧
    mass m (-b) = mass m b ∧
    plus (times (mass m b) (daughter b)) (times (mass m (-b)) (daughter (-b))) =
      plus (times m (source 6)) (times m (source (-6))) ∧
    Plunges (daughter b) ∧ Plunges (daughter (-b)) ∧
    plungeR (daughter (-b)) = plungeR (daughter b) := by
  obtain ⟨hp,he⟩ := counts_mass hm (slow h)
  exact ⟨control (.inl rfl),control (.inr rfl),plunges merged_drop,hp,he,conserve m (slow h),
    plunges (daughter_drop h),plunges (daughter_drop (reflected h)),(same_curve b).1⟩

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
