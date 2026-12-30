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

public import Papers.quantum_learning_and_measurement.ReceiverWindow
public import Papers.quantum_learning_and_measurement.ReceiverVectors

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact lower quadratics and their integer tangents
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- Fields of `Term` for exact lower quadratics and their integer tangents: `rows`, `weight`. -/
structure Term where
  /-- `Term.rows` has type `List Entry`. -/
  rows : List Entry
  /-- `Term.weight` has type `ℕ`. -/
  weight : ℕ

/-- `Term.X` is given by `-(t.rows.map Entry.x).sum`. -/
def Term.X (t : Term) : ℤ := -(t.rows.map Entry.x).sum
/-- `Term.Y` is given by `-(t.rows.map Entry.y).sum`. -/
def Term.Y (t : Term) : ℤ := -(t.rows.map Entry.y).sum
/-- `Term.S` is given by `(t.rows.map Entry.dot).sum + t.X*a.x + t.Y*a.y`. -/
def Term.S (t : Term) (a : Point) : ℤ := (t.rows.map Entry.dot).sum + t.X*a.x + t.Y*a.y

/-- `Term.height` is given by `t.weight*(t.S a)^2`. -/
def Term.height (a : Point) (t : Term) : ℤ := t.weight*(t.S a)^2
/-- `Term.gradX` is given by `2*t.weight*(t.S a)*t.X`. -/
def Term.gradX (a : Point) (t : Term) : ℤ := 2*t.weight*(t.S a)*t.X
/-- `Term.gradY` is given by `2*t.weight*(t.S a)*t.Y`. -/
def Term.gradY (a : Point) (t : Term) : ℤ := 2*t.weight*(t.S a)*t.Y

/-- `Term.form` is given by `t.weight*(whole t.rows (probe w))^2`. -/
def Term.form (w : Fit) (t : Term) : ℝ := t.weight*(whole t.rows (probe w))^2

/-- `quadratic` is given by `(ts.map (Term.form w)).sum`. -/
def quadratic (ts : List Term) (w : Fit) := (ts.map (Term.form w)).sum
/-- `height` is given by `(ts.map (Term.height a)).sum`. -/
def height (ts : List Term) (a : Point) := (ts.map (Term.height a)).sum
/-- `gradX` is given by `(ts.map (Term.gradX a)).sum`. -/
def gradX (ts : List Term) (a : Point) := (ts.map (Term.gradX a)).sum
/-- `gradY` is given by `(ts.map (Term.gradY a)).sum`. -/
def gradY (ts : List Term) (a : Point) := (ts.map (Term.gradY a)).sum

theorem Term.displacement (a : Point) (w : Fit) (t : Term) :
    whole t.rows (probe w) = (t.S a:ℝ) + t.X * (w.1-a.x) + t.Y * (w.2-a.y) := by
  simp only [whole,probe,Term.S,Term.X,Term.Y]
  push_cast
  ring

theorem Term.tangent (a : Point) (w : Fit) (t : Term) :
    (height a t : ℝ) + gradX a t * (w.1-a.x) + gradY a t * (w.2-a.y) ≤ form w t := by
  rw [height,gradX,gradY,form,displacement a w t]
  push_cast
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) t.weight)
    (sq_nonneg ((t.X:ℝ)*(w.1-a.x) + t.Y*(w.2-a.y)))
  linarith only [h]

theorem tangent (ts : List Term) (a : Point) (w : Fit) :
    (height ts a:ℝ) + gradX ts a * (w.1-a.x) + gradY ts a * (w.2-a.y) ≤ quadratic ts w := by
  induction ts with
  | nil => simp [height,gradX,gradY,quadratic]
  | cons t ts ih =>
    simp only [height,gradX,gradY,quadratic,List.map_cons,List.sum_cons,Int.cast_add] at ih ⊢
    linarith only [t.tangent a w,ih]

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
