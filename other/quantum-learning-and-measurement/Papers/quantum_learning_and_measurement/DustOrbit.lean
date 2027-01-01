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
# An arbitrary orbital phase, light travel time and receiving epoch
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate

/-- Fields of `Orbit` for an arbitrary orbital phase, light travel time and receiving epoch:
`radius`, `omega`, `aspect`, `phase`, `epoch`, `delay`, `weight`. -/
structure Orbit where
  /-- `Orbit.radius` has type `ℝ`. -/
  radius : ℝ
  /-- `Orbit.omega` has type `ℝ`. -/
  omega : ℝ
  /-- `Orbit.aspect` has type `ℝ`. -/
  aspect : ℝ
  /-- `Orbit.phase` has type `ℝ`. -/
  phase : ℝ
  /-- `Orbit.epoch` has type `ℝ`. -/
  epoch : ℝ
  /-- `Orbit.delay` has type `ℝ`. -/
  delay : ℝ
  /-- `Orbit.weight` has type `ℝ`. -/
  weight : ℝ

namespace Orbit
variable (o : Orbit)

/-- `angle` is given by `o.phase + o.omega * (o.epoch + t - o.delay)`. -/
def angle (t : ℝ) := o.phase + o.omega * (o.epoch + t - o.delay)

/-- `sky` is given by `o.radius * ((Real.cos (o.angle t):ℂ) + Complex.I*o.aspect*(Real.sin
(o.angle t):ℂ))`. -/
def sky (t : ℝ) : ℂ :=
  o.radius * ((Real.cos (o.angle t):ℂ) + Complex.I*o.aspect*(Real.sin (o.angle t):ℂ))

/-- `speed` is given by `(o.radius:ℂ)*o.omega * (-(Real.sin (o.angle t):ℂ) +
Complex.I*o.aspect*(Real.cos (o.angle t):ℂ))`. -/
def speed (t : ℝ) : ℂ :=
  (o.radius:ℂ)*o.omega * (-(Real.sin (o.angle t):ℂ) + Complex.I*o.aspect*(Real.cos (o.angle t):ℂ))

/-- `source` is given by `o.weight * (o.sky t * o.sky t)`. -/
def source (t : ℝ) : ℂ := o.weight * (o.sky t * o.sky t)

/-- `incident` is given by `binary o.sky o.speed o.omega o.weight`. -/
def incident : ℝ → ℂ := binary o.sky o.speed o.omega o.weight

theorem angle_rate (t : ℝ) : HasDerivAt o.angle o.omega t := by
  have h := ((((hasDerivAt_id' t).const_add o.epoch).sub_const o.delay).const_mul
    o.omega).const_add o.phase
  simpa only [mul_one,angle] using! h

theorem sky_rate (t : ℝ) : HasDerivAt o.sky (o.speed t) t := by
  have h := o.angle_rate t
  convert (h.cos.ofReal_comp.fun_add (h.sin.ofReal_comp.const_mul (Complex.I*o.aspect))).const_mul
    (o.radius:ℂ) using 1
  · rfl
  unfold speed
  push_cast
  ring

theorem speed_rate (t : ℝ) : HasDerivAt o.speed (-((o.omega:ℂ)^2)*o.sky t) t := by
  have h := o.angle_rate t
  convert (h.sin.ofReal_comp.neg.fun_add
    (h.cos.ofReal_comp.const_mul (Complex.I*o.aspect))).const_mul
    ((o.radius:ℂ)*o.omega) using 1
  · rfl
  unfold sky
  push_cast
  ring

theorem radiates : Radiates o.source o.incident := quadrupole o.weight o.sky_rate o.speed_rate

end Orbit

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
