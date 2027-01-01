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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpinClock

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite random choices of deterministic operations
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
namespace Spin
open Probe Volterra Joint

variable {l b r t : ℝ} {j : Fin 3} {g : Choice}

/-- Sweep in finite random choices of deterministic operations. -/
inductive Sweep (X : Type) where
  | fixed (x : X)
  | fair (P Q : Sweep X)
  | draw (w : Lottery Choice) (next : Choice → Sweep X)

namespace Sweep
variable {X Y : Type}

/-- `avg` in finite random choices of deterministic operations. -/
def avg (f : X → ℝ) : Sweep X → ℝ
  | .fixed x => f x
  | .fair P Q => (avg f P + avg f Q)/2
  | .draw w next => w.average (fun c => avg f (next c))

/-- `bind` in finite random choices of deterministic operations. -/
def bind (f : X → Sweep Y) : Sweep X → Sweep Y
  | .fixed x => f x
  | .fair P Q => .fair (bind f P) (bind f Q)
  | .draw w next => .draw w (fun c => bind f (next c))

theorem avg_bind (P : Sweep X) (f : X → Sweep Y) (g : Y → ℝ) :
    (P.bind f).avg g = P.avg (fun x => (f x).avg g) := by
  induction P with
  | fixed x => rfl
  | fair P Q hp hq => rw [bind,avg,hp,hq,avg]
  | draw w next ih => simp only [bind,avg,ih]

theorem avg_add (P : Sweep X) (f g : X → ℝ) :
    P.avg (fun x => f x + g x) = P.avg f + P.avg g := by
  induction P with
  | fixed x => rfl
  | fair P Q hp hq => rw [avg,hp,hq,avg,avg]; ring
  | draw w next ih => simp only [avg,ih,w.add]

theorem avg_bound (P : Sweep X) {f g : X → ℝ} {d : ℝ}
    (h : ∀ x, |f x - g x| ≤ d) : |P.avg f - P.avg g| ≤ d := by
  induction P with
  | fixed x => exact h x
  | fair P Q hp hq =>
    rw [avg,avg,abs_le]
    rw [abs_le] at hp hq
    constructor <;> linarith
  | draw w next ih =>
    simpa only [avg,Real.norm_eq_abs] using w.norm_sub
      (f := fun c => (next c).avg f) (g := fun c => (next c).avg g)
      (c := d) (fun c => by rw [Real.norm_eq_abs]; exact ih c)


end Sweep
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
