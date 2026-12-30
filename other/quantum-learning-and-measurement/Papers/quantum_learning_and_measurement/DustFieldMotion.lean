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

public import Papers.quantum_learning_and_measurement.DustQuadrupole

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Radiated strain and tidal field of one projected mass
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate


/-- Fields of `Track` for radiated strain and tidal field of one projected mass: `z`, `v`, `a`,
`j`, `s`. -/
structure Track where
  /-- `Track.z` has type `ℝ → ℂ`. -/
  z : ℝ → ℂ
  /-- `Track.v` has type `ℝ → ℂ`. -/
  v : ℝ → ℂ
  /-- `Track.a` has type `ℝ → ℂ`. -/
  a : ℝ → ℂ
  /-- `Track.j` has type `ℝ → ℂ`. -/
  j : ℝ → ℂ
  /-- `Track.s` has type `ℝ → ℂ`. -/
  s : ℝ → ℂ

/-- Fields of `Regular` for radiated strain and tidal field of one projected mass: `position`,
`velocity`, `acceleration`, `jerk`. -/
structure Regular (x : Track) : Prop where
  /-- `Regular.position` has type `∀ t, HasDerivAt x.z (x.v t) t`. -/
  position : ∀ t, HasDerivAt x.z (x.v t) t
  /-- `Regular.velocity` has type `∀ t, HasDerivAt x.v (x.a t) t`. -/
  velocity : ∀ t, HasDerivAt x.v (x.a t) t
  /-- `Regular.acceleration` has type `∀ t, HasDerivAt x.a (x.j t) t`. -/
  acceleration : ∀ t, HasDerivAt x.a (x.j t) t
  /-- `Regular.jerk` has type `∀ t, HasDerivAt x.j (x.s t) t`. -/
  jerk : ∀ t, HasDerivAt x.j (x.s t) t

/-- `moment` is given by `m * (x.z t)^2`. -/
def moment (m : ℂ) (x : Track) (t : ℝ) := m * (x.z t)^2
/-- `first` is given by `2*m*(x.z t*x.v t)`. -/
def first (m : ℂ) (x : Track) (t : ℝ) := 2*m*(x.z t*x.v t)
/-- `strain` is given by `2*m*((x.v t)^2 + x.z t*x.a t)`. -/
def strain (m : ℂ) (x : Track) (t : ℝ) := 2*m*((x.v t)^2 + x.z t*x.a t)
/-- `third` is given by `2*m*(3*x.v t*x.a t + x.z t*x.j t)`. -/
def third (m : ℂ) (x : Track) (t : ℝ) := 2*m*(3*x.v t*x.a t + x.z t*x.j t)
/-- `field` is given by `m*(x.z t*x.s t + 4*x.v t*x.j t + 3*(x.a t)^2)`. -/
def field (m : ℂ) (x : Track) (t : ℝ) :=
  m*(x.z t*x.s t + 4*x.v t*x.j t + 3*(x.a t)^2)

theorem single {x : Track} (h : Regular x) (m : ℂ) (t : ℝ) :
    HasDerivAt (moment m x) (first m x t) t ∧
    HasDerivAt (first m x) (strain m x t) t ∧
    HasDerivAt (strain m x) (third m x t) t ∧
    HasDerivAt (third m x) (2 * field m x t) t := by
  have hz := h.position t
  have hv := h.velocity t
  have ha := h.acceleration t
  have hj := h.jerk t
  refine ⟨?_,?_,?_,?_⟩
  · convert (hz.mul hz).const_mul m using 1
    · funext u; simp only [moment,pow_two,Pi.mul_apply]
    · unfold first; ring
  · convert (hz.mul hv).const_mul (2*m) using 1
    · rfl
    · unfold strain; ring
  · convert ((hv.mul hv).fun_add (hz.mul ha)).const_mul (2*m) using 1
    · funext u; simp only [strain,pow_two,Pi.mul_apply]
    · unfold third; ring
  · have hw := ((hv.mul ha).const_mul (3:ℂ)).fun_add (hz.mul hj)
    convert hw.const_mul (2*m) using 1
    · funext u
      simp only [third,Pi.mul_apply]
      ring
    · unfold field; ring

theorem single_radiates {x : Track} (h : Regular x) (m : ℂ) :
    Radiates (moment m x) (field m x) :=
  ⟨⟨first m x,strain m x,third m x,single h m⟩⟩

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
