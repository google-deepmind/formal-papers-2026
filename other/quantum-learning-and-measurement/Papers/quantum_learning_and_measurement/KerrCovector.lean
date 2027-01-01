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

public import Papers.quantum_learning_and_measurement.KerrTurning

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equatorial mass shell, Killing energy and covariant radial momentum
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

/-- Covariant momentum per unit rest mass at the equator. The components are
−p_t, p_φ, p_r and the signed component along the unit normal, p_θ / r. -/
@[ext] structure Momentum where
  /-- The negative covariant time component per unit rest mass. -/
  e : ℝ
  /-- `Momentum.l` has type `ℝ`. -/
  l : ℝ
  /-- `Momentum.p` has type `ℝ`. -/
  p : ℝ
  /-- `Momentum.z` has type `ℝ`. -/
  z : ℝ

/-- `times` is given by `⟨b*u.e,b*u.l,b*u.p,b*u.z⟩`. -/
def times (b : ℝ) (u : Momentum) : Momentum :=
  ⟨b*u.e,b*u.l,b*u.p,b*u.z⟩
/-- `plus` is given by `⟨u.e+v.e,u.l+v.l,u.p+v.p,u.z+v.z⟩`. -/
def plus (u v : Momentum) : Momentum :=
  ⟨u.e+v.e,u.l+v.l,u.p+v.p,u.z+v.z⟩
/-- `diff` is given by `⟨u.e-v.e,u.l-v.l,u.p-v.p,u.z-v.z⟩`. -/
def diff (u v : Momentum) : Momentum :=
  ⟨u.e-v.e,u.l-v.l,u.p-v.p,u.z-v.z⟩
/-- `carter` is given by `(start*u.z)^2`. -/
def carter (u : Momentum) := (start*u.z)^2
/-- `delta` is given by `start^2 - 2*start + spin^2`. -/
def delta := start^2 - 2*start + spin^2
/-- `normSq` is given by `((u.l-spin*u.e)^2 - ((start^2+spin^2)*u.e-spin*u.l)^2/delta +
delta*u.p^2)/start^2 + u.z^2`. -/
def normSq (u : Momentum) : ℝ :=
  ((u.l-spin*u.e)^2 - ((start^2+spin^2)*u.e-spin*u.l)^2/delta +
    delta*u.p^2)/start^2 + u.z^2
/-- `radialSpeed` is given by `delta*u.p/start^2`. -/
def radialSpeed (u : Momentum) := delta*u.p/start^2
/-- `futureTime` is given by
`(((start^2+spin^2)^2-spin^2*delta)*u.e-2*spin*start*u.l)/(start^2*delta)`. -/
def futureTime (u : Momentum) :=
  (((start^2+spin^2)^2-spin^2*delta)*u.e-2*spin*start*u.l)/(start^2*delta)

theorem metric_gaps : 0 < delta ∧ start^2/2 < delta ∧ delta < start^2 := by
  norm_num [delta,start,spin]

theorem shell_identity (u : Momentum) :
    start^2*delta*(normSq u + 1) =
      (delta*u.p)^2 - radial spin u.e u.l (carter u) start := by
  have h := metric_gaps.1
  have hR : 0 < start := by norm_num [start]
  unfold normSq radial carter
  field_simp
  unfold delta
  ring

theorem shell_iff (u : Momentum) :
    normSq u = -1 ↔ (delta*u.p)^2 = radial spin u.e u.l (carter u) start := by
  have h := shell_identity u
  have hp : 0 < start^2*delta := by have := metric_gaps.1; norm_num [start]; positivity
  conv_rhs => rw [← sub_eq_zero,← h,mul_eq_zero,or_iff_right hp.ne']
  constructor <;> intro h' <;> linarith

theorem scale_sq (b : ℝ) (u : Momentum) : normSq (times b u) = b^2*normSq u := by
  simp only [normSq,times]
  ring

theorem parallelogram (u v : Momentum) :
    normSq (plus u v) + normSq (diff u v) = 2*normSq u + 2*normSq v := by
  simp only [normSq,plus,diff]
  ring

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
