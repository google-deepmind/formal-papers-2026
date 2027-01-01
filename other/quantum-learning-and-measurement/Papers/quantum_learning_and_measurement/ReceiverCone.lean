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

public import Papers.quantum_learning_and_measurement.ReceiverPlane

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The four cones outside a proposed fit window
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- Face in the four cones outside a proposed fit window. -/
inductive Face
  | west | east | south | north

/-- `Face.main` is given by `match b with | .west => -x | .east => x | .south => -y | .north =>
y`. -/
def Face.main (b : Face) (x y : ℝ) : ℝ :=
  match b with
  | .west => -x
  | .east => x
  | .south => -y
  | .north => y

/-- `Face.across` is given by `match b with | .west | .east => y | .south | .north => x`. -/
def Face.across (b : Face) (x y : ℝ) : ℝ :=
  match b with
  | .west | .east => y
  | .south | .north => x

/-- `Face.integer` is given by `match b with | .west => -x | .east => x | .south => -y | .north =>
y`. -/
def Face.integer (b : Face) (x y : ℤ) : ℤ :=
  match b with
  | .west => -x
  | .east => x
  | .south => -y
  | .north => y

/-- `Face.lateral` is given by `match b with | .west | .east => y | .south | .north => x`. -/
def Face.lateral (b : Face) (x y : ℤ) : ℤ :=
  match b with
  | .west | .east => y
  | .south | .north => x

/-- `Face.advance` is given by `match b with | .west => ⟨c.x-r,c.y⟩ | .east => ⟨c.x+r,c.y⟩ |
.south => ⟨c.x,c.y-r⟩ | .north => ⟨c.x,c.y+r⟩`. -/
def Face.advance (b : Face) (c : Point) (r : ℕ) : Point :=
  match b with
  | .west => ⟨c.x-r,c.y⟩
  | .east => ⟨c.x+r,c.y⟩
  | .south => ⟨c.x,c.y-r⟩
  | .north => ⟨c.x,c.y+r⟩

/-- `Face.cone` in the four cones outside a proposed fit window. -/
def Face.cone (b : Face) (c : Point) (r : ℕ) (w : Fit) :=
  let x := w.1 - (c.x:ℝ)
  let y := w.2 - (c.y:ℝ)
  (r:ℝ) ≤ b.main x y ∧ |b.across x y| ≤ b.main x y

theorem Face.coordinates (b : Face) (c : Point) (r : ℕ) (w : Fit) (gx gy : ℤ) :
    let a := b.advance c r
    let x := w.1 - (c.x:ℝ)
    let y := w.2 - (c.y:ℝ)
    (gx:ℝ)*(w.1-a.x) + gy*(w.2-a.y) =
      (b.integer gx gy:ℝ)*(b.main x y-r) + b.lateral gx gy * b.across x y := by
  cases b <;> simp only [advance,integer,lateral,main,across,Int.cast_neg,Int.cast_add,Int.cast_sub,
      Int.cast_natCast] <;> ring

theorem exterior {c : Point} {r : ℕ} {w : Fit} (h : ¬Inside c.center r w) :
    ∃ b : Face, b.cone c r w := by
  let x := w.1-(c.x:ℝ)
  let y := w.2-(c.y:ℝ)
  change ¬ (|x| < r ∧ |y| < r) at h
  rcases le_total |x| |y| with hxy|hyx
  · have hr : (r:ℝ) ≤ |y| := le_of_not_gt (fun hy => h ⟨hxy.trans_lt hy,hy⟩)
    rcases le_total 0 y with hp|hn
    · rw [abs_of_nonneg hp] at hr hxy
      exact ⟨.north,hr,hxy⟩
    · rw [abs_of_nonpos hn] at hr hxy
      exact ⟨.south,hr,hxy⟩
  · have hr : (r:ℝ) ≤ |x| := le_of_not_gt (fun hx => h ⟨hx,hyx.trans_lt hx⟩)
    rcases le_total 0 x with hp|hn
    · rw [abs_of_nonneg hp] at hr hyx
      exact ⟨.east,hr,hyx⟩
    · rw [abs_of_nonpos hn] at hr hyx
      exact ⟨.west,hr,hyx⟩

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
