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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two polarizations, three samples per panel and a removable background
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- Integer coordinates of a sample in the two polarization directions. -/
structure Point where
  /-- Sample coordinate along the plus polarization. -/
  x : ℤ
  /-- Sample coordinate along the cross polarization. -/
  y : ℤ
  deriving DecidableEq

/-- Signal coefficient and the two background coefficients. -/
structure Direction where
  /-- Coefficient multiplying the sample coordinates. -/
  signal : ℝ
  /-- Background in the plus polarization. -/
  plus : ℝ
  /-- Background in the cross polarization. -/
  cross : ℝ

/-- Unit signal with background chosen to cancel it at c. -/
def residual (c : Point) : Direction := ⟨1, -(c.x : ℝ), -(c.y : ℝ)⟩

/-- The squared-separation fraction times the unit vector at twice the angle. -/
structure Axis where
  /-- First component of the weighted direction at twice the angle. -/
  x : ℝ
  /-- Second component of the weighted direction at twice the angle. -/
  y : ℝ
  /-- `Axis.valid` has type `x^2 + y^2 ≤ 1`. -/
  valid : x^2 + y^2 ≤ 1

/-- Three sample points in measurement order. -/
structure Panel where
  /-- First sample point. -/
  a : Point
  /-- Middle sample point, with weight four. -/
  b : Point
  /-- Final sample point. -/
  c : Point
  deriving DecidableEq

/-- One admissible axis for each of the three samples. -/
structure Orientation where
  /-- Axis for the first sample. -/
  a : Axis
  /-- Axis for the middle sample. -/
  b : Axis
  /-- Axis for the final sample. -/
  c : Axis

/-- Project the signal and background at a point onto the selected axis. -/
def Axis.rate (z : Axis) (f : Point) (d : Direction) : ℝ :=
  z.x * (d.signal * f.x + d.plus) + z.y * (d.signal * f.y + d.cross)

/-- Sum the three projected rates with weights one, four and one. -/
def Orientation.rate (z : Orientation) (p : Panel) (d : Direction) : ℝ :=
  z.a.rate p.a d + 4 * z.b.rate p.b d + z.c.rate p.c d

/-- Squared Euclidean distance between two sample points. -/
def Point.sq (p c : Point) : ℤ := (p.x-c.x)^2+(p.y-c.y)^2

theorem Axis.bound (z : Axis) (p c : Point) (r : ℕ) (h : p.sq c ≤ (r : ℤ) ^ 2) :
    |z.rate p (residual c)| ≤ r := by
  have he : ((p.x : ℝ) - c.x)^2 + ((p.y : ℝ) - c.y)^2 ≤ (r : ℝ)^2 := by
    unfold Point.sq at h
    exact_mod_cast h
  have hb := mul_le_mul_of_nonneg_right z.valid
    (add_nonneg (sq_nonneg ((p.x : ℝ) - c.x)) (sq_nonneg ((p.y : ℝ) - c.y)))
  apply le_of_sq_le_sq _ (Nat.cast_nonneg r)
  rw [sq_abs]
  simp only [Axis.rate, residual, one_mul, ← sub_eq_add_neg]
  nlinarith only [hb, he, sq_nonneg
    (z.x * ((p.y : ℝ) - c.y) - z.y * ((p.x : ℝ) - c.x))]

/-- One integer radius for each sample on a panel. -/
structure Radii where
  /-- Covering radius of the first sample. -/
  a : ℕ
  /-- Covering radius of the middle sample. -/
  b : ℕ
  /-- Covering radius of the last sample. -/
  c : ℕ

/-- Sum the three radii with the same weights as the panel response. -/
def Radii.total (r : Radii) := r.a + 4 * r.b + r.c

/-- Check all three squared-distance bounds about a common center. -/
def Radii.covers (r : Radii) (c : Point) (p : Panel) : Bool :=
  decide (p.a.sq c ≤ (r.a : ℤ)^2) &&
  decide (p.b.sq c ≤ (r.b : ℤ)^2) &&
  decide (p.c.sq c ≤ (r.c : ℤ)^2)

theorem Orientation.bound (z : Orientation) {p : Panel} {c : Point}
    {r : Radii} (h : r.covers c p = true) :
    |z.rate p (residual c)| ≤ r.total := by
  simp only [Radii.covers, Bool.and_eq_true, decide_eq_true_eq] at h
  have ha := abs_le.mp (z.a.bound p.a c r.a h.1.1)
  have hb := abs_le.mp (z.b.bound p.b c r.b h.1.2)
  have hc := abs_le.mp (z.c.bound p.c c r.c h.2)
  unfold Orientation.rate Radii.total
  push_cast
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A fixed, unconstrained list of orientations, one for each supplied panel. -/
inductive Response (d : Direction) : List Panel → ℝ → Prop
  | nil : Response d [] 0
  | cons {p : Panel} {ps : List Panel} {y : ℝ}
      (z : Orientation) (tail : Response d ps y) :
      Response d (p :: ps) (z.rate p d + y)

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
