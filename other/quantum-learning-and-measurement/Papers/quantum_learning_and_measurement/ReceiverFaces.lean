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

public import Papers.quantum_learning_and_measurement.ReceiverCone

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A certificate excluding every point beyond a face
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `decimals` is given by `10^28`. -/
def decimals : ℕ := 10^28

/-- Fields of `Plane` for A certificate excluding every point beyond a face: `scale`, `terms`. -/
structure Plane where
  /-- `Plane.scale` has type `ℕ`. -/
  scale : ℕ
  /-- `Plane.terms` has type `List Term`. -/
  terms : List Term

/-- `Plane.unit` is given by `decimals*p.scale^2`. -/
def Plane.unit (p : Plane) : ℕ := decimals*p.scale^2

/-- `Plane.above` in A certificate excluding every point beyond a face. -/
def Plane.above (p : Plane) (b : Face) (c : Point) (r u : ℕ) : Bool :=
  let a := b.advance c r
  let x := gradX p.terms a
  let y := gradY p.terms a
  decide (|(b.lateral x y)| < b.integer x y) &&
    decide ((u:ℤ)*p.unit + r*|(b.lateral x y)| < height p.terms a)

theorem outside_shift {x y g h r : ℝ} (hr : r ≤ x) (hy : |y| ≤ x) (hg : |h| ≤ g) :
    -(r*|h|) ≤ g*(x-r)+h*y := by
  have h0 : -(|h| * x) ≤ h*y := by
    apply neg_le.mp
    exact (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  linarith only [h0,mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hr)]

theorem Plane.exclude {p : Plane} {b : Face} {c : Point} {r u : ℕ} {w : Fit}
    (h : p.above b c r u = true) (hw : b.cone c r w) :
    (u:ℝ)*p.unit < quadratic p.terms w := by
  let a := b.advance c r
  let x := gradX p.terms a
  let y := gradY p.terms a
  let m := b.integer x y
  let l := b.lateral x y
  have hc : |l| < m ∧ (u:ℤ)*p.unit + r*|l| < height p.terms a := by
    simpa only [above,Bool.and_eq_true,decide_eq_true_eq] using h
  have he : |(l:ℝ)| ≤ m := by exact_mod_cast hc.1.le
  have hh : (u:ℝ)*p.unit + r*|(l:ℝ)| < height p.terms a := by exact_mod_cast hc.2
  have ht := tangent p.terms a w
  rw [add_assoc,Face.coordinates b c r w] at ht
  have hs := outside_shift hw.1 hw.2 he
  exact lt_of_lt_of_le (by linarith only [hh,hs]) ht

/-- `Plane.under` is given by `∀ w, quadratic p.terms w ≤ (p.unit:ℝ)*Q w`. -/
def Plane.under (p : Plane) (Q : Fit → ℝ) :=
  ∀ w, quadratic p.terms w ≤ (p.unit:ℝ)*Q w

theorem four_faces {P : Face → Plane} {c : Point} {r u : ℕ} {Q : Fit → ℝ}
    (h : ∀ b, (P b).above b c r u = true) (hl : ∀ b, (P b).under Q)
    (w : Fit) (hw : ¬Inside c.center r w) : (u:ℝ) < Q w := by
  obtain ⟨b,hb⟩ := exterior hw
  have ht := (Plane.exclude (h b) hb).trans_le (hl b w)
  rw [mul_comm (u:ℝ)] at ht
  exact lt_of_mul_lt_mul_left ht (Nat.cast_nonneg _)

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
