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

public import Papers.quantum_learning_and_measurement.DustMoment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The seven two-polarization fields at a common sequence of epochs
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field.Samples

open Set Filter Topology
open scoped ComplexConjugate

/-- Each coordinate is expressed in units of 10⁻⁷⁰ s⁻². The three
integer radii are witnesses, checked independently against both entries. -/
structure Row where
  /-- `Row.planet` has type `Point`. -/
  planet : Point
  /-- `Row.resolved` has type `Point`. -/
  resolved : Point
  /-- `Row.coarse` has type `Point`. -/
  coarse : Point
  /-- `Row.forces` has type `Point`. -/
  forces : Point
  /-- `Row.orbit` has type `Point`. -/
  orbit : Point
  /-- `Row.lunar` has type `Point`. -/
  lunar : Point
  /-- `Row.jacobi` has type `Point`. -/
  jacobi : Point
  /-- `Row.rEarth` has type `ℕ`. -/
  rEarth : ℕ
  /-- `Row.rPlanet` has type `ℕ`. -/
  rPlanet : ℕ
  /-- `Row.rResolved` has type `ℕ`. -/
  rResolved : ℕ

/-- `plus` is given by `⟨p.x+q.x,p.y+q.y⟩`. -/
def plus (p q : Point) : Point := ⟨p.x+q.x,p.y+q.y⟩
/-- `minus` is given by `⟨p.x-q.x,p.y-q.y⟩`. -/
def minus (p q : Point) : Point := ⟨p.x-q.x,p.y-q.y⟩
/-- `Row.earth` is given by `plus e.orbit e.lunar`. -/
def Row.earth (e : Row) : Point := plus e.orbit e.lunar
/-- `Row.orbitDelta` is given by `minus e.jacobi e.orbit`. -/
def Row.orbitDelta (e : Row) : Point := minus e.jacobi e.orbit
/-- `Row.coarseDelta` is given by `minus e.coarse e.resolved`. -/
def Row.coarseDelta (e : Row) : Point := minus e.coarse e.resolved
/-- `Row.forceDelta` is given by `minus e.forces e.resolved`. -/
def Row.forceDelta (e : Row) : Point := minus e.forces e.resolved

/-- `power` is given by `p.x*p.x + p.y*p.y`. -/
def power (p : Point) : ℤ := p.x*p.x + p.y*p.y
/-- `sumPower` is given by `(xs.map fun x => power (f x)).sum`. -/
def sumPower (f : Row → Point) (xs : List Row) : ℤ := (xs.map fun x => power (f x)).sum

/-- `conversion` is given by `10^70`. -/
def conversion : ℝ := 10^70
/-- `physical` is given by `pair p / (conversion : ℂ)`. -/
def physical (p : Point) := pair p / (conversion : ℂ)
/-- `rms` is given by `Real.sqrt (((xs.map fun x => ‖physical (f x)‖^2).sum) / xs.length)`. -/
def rms (f : Row → Point) (xs : List Row) : ℝ :=
  Real.sqrt (((xs.map fun x => ‖physical (f x)‖^2).sum) / xs.length)

theorem power_physical (p : Point) :
    ‖physical p‖^2 = (power p:ℝ)/conversion^2 := by
  rw [physical,norm_div,div_pow,pair_squared,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp [power,sq]

theorem sum_power (f : Row → Point) (xs : List Row) :
    (xs.map fun x => ‖physical (f x)‖^2).sum = (sumPower f xs:ℝ)/conversion^2 := by
  induction xs with
  | nil => simp [sumPower]
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,ih,power_physical]
    simp [sumPower,add_div]

theorem rms_eq (f : Row → Point) (xs : List Row) :
    rms f xs = Real.sqrt (((sumPower f xs:ℝ)/conversion^2) / xs.length) := by
  rw [rms,sum_power]

theorem same_lunar (e : Row) :
    physical (plus e.jacobi e.lunar) - physical e.earth = physical e.orbitDelta := by
  rw [physical,physical,physical,← sub_div]
  congr 1
  simp only [Row.earth,Row.orbitDelta,plus,minus,pair,Int.cast_add,Int.cast_sub]
  ring

/-- `panels` in the seven two-polarization fields at a common sequence of epochs. -/
def panels : List Point → List Panel
  | a :: b :: c :: xs => ⟨a,b,c⟩ :: panels (c::xs)
  | _ => []

end QuantumLearning.Receiver.Grain.Field.Samples


end

end Papers.quantum_learning_and_measurement
