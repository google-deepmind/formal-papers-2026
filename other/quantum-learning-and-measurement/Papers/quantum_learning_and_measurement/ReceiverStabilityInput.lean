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

public import Papers.quantum_learning_and_measurement.ReceiverFiveBest
public import Papers.quantum_learning_and_measurement.ReceiverSingle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common offset, three arbitrary errors per panel and a known visibility
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


/-- Fields of `Sample` for A common offset, three arbitrary errors per panel and a known
visibility: `old`, `a`, `b`, `c`, `v`. -/
structure Sample where
  /-- `Sample.old` has type `Panel`. -/
  old : Panel
  /-- `Sample.a` has type `Fit`. -/
  a : Fit
  /-- `Sample.b` has type `Fit`. -/
  b : Fit
  /-- `Sample.c` has type `Fit`. -/
  c : Fit
  /-- `Sample.v` has type `ℝ`. -/
  v : ℝ

/-- Abbreviation for `Panel → Orientation → Prop`. -/
abbrev Rule := Panel → Orientation → Prop

/-- `arbitrary` is given by `fun _ _ => True`. -/
def arbitrary : Rule := fun _ _ => True

/-- `prescribed` is given by `fun p z => z = directions w p`. -/
def prescribed (w : Fit) : Rule := fun p z => z = directions w p

/-- `within` is given by `Real.sqrt (x.1^2+x.2^2) ≤ ε`. -/
def within (ε : ℝ) (x : Fit) := Real.sqrt (x.1^2+x.2^2) ≤ ε

/-- `admissible` is given by `within ε p.a ∧ within ε p.b ∧ within ε p.c ∧ 0 < p.v ∧ p.v ≤
991/1000`. -/
def admissible (ε : ℝ) (p : Sample) :=
  within ε p.a ∧ within ε p.b ∧ within ε p.c ∧ 0 < p.v ∧ p.v ≤ 991/1000

/-- `old` is given by `ps.map Sample.old`. -/
def old (ps : List Sample) := ps.map Sample.old

/-- `grouped` is given by `gs.map old`. -/
def grouped (gs : List (List Sample)) := gs.map old

/-- `shift` is given by `⟨d.signal, d.plus + d.signal*q.1, d.cross + d.signal*q.2⟩`. -/
def shift (q : Fit) (d : Direction) : Direction :=
  ⟨d.signal, d.plus + d.signal*q.1, d.cross + d.signal*q.2⟩

/-- `perturbed` is given by `(p.x + q.1 + e.1, p.y + q.2 + e.2)`. -/
def perturbed (p : Point) (q e : Fit) : Fit :=
  (p.x + q.1 + e.1, p.y + q.2 + e.2)

/-- `projection` is given by `z.x * (d.signal * f.1 + d.plus) + z.y * (d.signal * f.2 + d.cross)`.
-/
def projection (z : Axis) (f : Fit) (d : Direction) :=
  z.x * (d.signal * f.1 + d.plus) + z.y * (d.signal * f.2 + d.cross)

/-- `correction` is given by `z.x*e.1 + z.y*e.2`. -/
def correction (z : Axis) (e : Fit) := z.x*e.1 + z.y*e.2

/-- `rate` is given by `projection z.a (perturbed p.old.a q p.a) d + 4*projection z.b (perturbed
p.old.b q p.b) d + projection z.c (perturbed p.old.c q p.c) d`. -/
def rate (q : Fit) (z : Orientation) (p : Sample) (d : Direction) :=
  projection z.a (perturbed p.old.a q p.a) d +
    4*projection z.b (perturbed p.old.b q p.b) d +
    projection z.c (perturbed p.old.c q p.c) d

/-- `delta` is given by `correction z.a p.a + 4*correction z.b p.b + correction z.c p.c`. -/
def delta (z : Orientation) (p : Sample) :=
  correction z.a p.a + 4*correction z.b p.b + correction z.c p.c

theorem split_projection (z : Axis) (p : Point) (q e : Fit) (d : Direction) :
    projection z (perturbed p q e) d = z.rate p (shift q d) + d.signal*correction z e := by
  simp only [projection,perturbed,Axis.rate,shift,correction]
  ring

theorem split_rate (q : Fit) (z : Orientation) (p : Sample) (d : Direction) :
    rate q z p d = z.rate p.old (shift q d) + d.signal*delta z p := by
  simp only [rate,split_projection,Orientation.rate,delta]
  ring

theorem rate_error {ε : ℝ} {p : Sample} (h : admissible ε p) (z : Orientation) :
    |delta z p| ≤ 6*ε := by
  have ha : |correction z.a p.a| ≤ ε := (axis_support _ _ _).trans h.1
  have hb : |correction z.b p.b| ≤ ε := (axis_support _ _ _).trans h.2.1
  have hc : |correction z.c p.c| ≤ ε := (axis_support _ _ _).trans h.2.2.1
  rw [abs_le] at ha hb hc
  rw [delta,abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
