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

public import Papers.quantum_learning_and_measurement.ReceiverCoupledWide

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single waveform for testing the limit of the five-sign rule
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


/-- `unitScale` is given by `1607756098248303380601130235483`. -/
def unitScale : ℕ := 1607756098248303380601130235483
/-- `axisScale` is given by `unitScale`. -/
def axisScale : ℝ := unitScale

/-- Fields of `Tick` for A single waveform for testing the limit of the five-sign rule: `x`, `z`,
`up`, `d`. -/
structure Tick where
  /-- `Tick.x` has type `Point`. -/
  x : Point
  /-- `Tick.z` has type `Point`. -/
  z : Point
  /-- `Tick.up` has type `Bool`. -/
  up : Bool
  /-- `Tick.d` has type `ℕ`. -/
  d : ℕ

/-- Fields of `Pulse` for A single waveform for testing the limit of the five-sign rule: `a`, `b`,
`c`. -/
structure Pulse where
  /-- `Pulse.a` has type `Tick`. -/
  a : Tick
  /-- `Pulse.b` has type `Tick`. -/
  b : Tick
  /-- `Pulse.c` has type `Tick`. -/
  c : Tick

/-- `Tick.pm` is given by `if t.up then 1 else -1`. -/
def Tick.pm (t : Tick) : ℤ := if t.up then 1 else -1
/-- `Tick.pow` is given by `t.pm*t.z.power`. -/
def Tick.pow (t : Tick) : ℤ := t.pm*t.z.power
/-- `Tick.cost` is given by `if t.up then 100000 else -99999`. -/
def Tick.cost (t : Tick) : ℤ := if t.up then 100000 else -99999
/-- `Tick.change` is given by `(allowance δ * (t.pm:ℝ) * (t.z.x/axisScale), allowance δ * (t.pm:ℝ)
* (t.z.y/axisScale))`. -/
def Tick.change (t : Tick) (δ : ℝ) : Fit :=
  (allowance δ * (t.pm:ℝ) * (t.z.x/axisScale),
    allowance δ * (t.pm:ℝ) * (t.z.y/axisScale))

/-- `Pulse.base` is given by `⟨p.a.x,p.b.x,p.c.x⟩`. -/
def Pulse.base (p : Pulse) : Panel := ⟨p.a.x,p.b.x,p.c.x⟩
/-- `Pulse.entry` is given by `⟨p.base,⟨p.a.z,p.b.z,p.c.z⟩⟩`. -/
def Pulse.entry (p : Pulse) : Entry := ⟨p.base,⟨p.a.z,p.b.z,p.c.z⟩⟩
/-- `Pulse.actual` is given by `⟨p.base,p.a.change δ,p.b.change δ,p.c.change δ,991/1000⟩`. -/
def Pulse.actual (δ : ℝ) (p : Pulse) : Sample :=
  ⟨p.base,p.a.change δ,p.b.change δ,p.c.change δ,991/1000⟩
/-- `Pulse.mass` is given by `p.a.pow + 4*p.b.pow + p.c.pow`. -/
def Pulse.mass (p : Pulse) : ℤ := p.a.pow + 4*p.b.pow + p.c.pow
/-- `Pulse.cost` is given by `p.a.cost + 4*p.b.cost + p.c.cost`. -/
def Pulse.cost (p : Pulse) : ℤ := p.a.cost + 4*p.b.cost + p.c.cost

/-- `field` is given by `ps.map (Pulse.actual δ)`. -/
def field (δ : ℝ) (ps : List Pulse) := ps.map (Pulse.actual δ)
/-- `applied` is given by `xs.map (field δ)`. -/
def applied (δ : ℝ) (xs : List (List Pulse)) := xs.map (field δ)
/-- `sumMass` is given by `(ps.map Pulse.mass).sum`. -/
def sumMass (ps : List Pulse) := (ps.map Pulse.mass).sum
/-- `sumCost` is given by `(ps.map Pulse.cost).sum`. -/
def sumCost (ps : List Pulse) := (ps.map Pulse.cost).sum

/-- `Tick.small` is given by `decide (t.z.power ≤ unitScale^2)`. -/
def Tick.small (t : Tick) : Bool := decide (t.z.power ≤ unitScale^2)
/-- `Pulse.small` is given by `p.a.small && p.b.small && p.c.small`. -/
def Pulse.small (p : Pulse) : Bool := p.a.small && p.b.small && p.c.small

variable {δ : ℝ} {w : Fit} {p : Pulse} {t : Tick}
variable {ps : List Pulse} {xs : List (List Pulse)} {r : Row} {rs : List Row}

theorem axisScale_pos : 0 < axisScale := by norm_num [axisScale,unitScale]

theorem Tick.power (h : t.small = true) : (t.z.power:ℝ) ≤ axisScale^2 := by
  rw [small,decide_eq_true_eq] at h
  unfold axisScale
  exact_mod_cast h

/-- `orient` is given by `t.z.orient axisScale axisScale_pos (Tick.power h)`. -/
def orient (t : Tick) (h : t.small = true) : Axis :=
  t.z.orient axisScale axisScale_pos (Tick.power h)

theorem flat_field (δ : ℝ) (xs : List (List Pulse)) :
    (applied δ xs).flatten = field δ xs.flatten := List.map_flatten.symm

theorem field_old (δ : ℝ) (ps : List Pulse) :
    old (field δ ps) = ps.map Pulse.base := by
  simp [old,field,Function.comp_def,Pulse.actual]

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
