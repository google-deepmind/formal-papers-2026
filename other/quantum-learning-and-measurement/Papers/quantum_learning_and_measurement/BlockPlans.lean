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

public import Papers.quantum_learning_and_measurement.BlockReports

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite implementations of the four tree operations

Emission and reset both close the current block with effect identity.
Delivery increments the current charge while decreasing the remaining
budget. A weighted instrument joins the finite child plans.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v w

open MeasureTheory
namespace Last

variable {B P M : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M]
  {r k n : ℕ} {Ω : Type v}
  {ρ : Mat (B × P) → Mat M} {p : Source B P → Set Ω → ℝ}

namespace Report

/-- `say` in finite implementations of the four tree operations. -/
def say (B P : Type u) [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
    (r : ℕ) (y : Ω) : Report B P Ω r where
  A := PUnit
  prob _ _ := 1
  cost _ := 0
  run := .stop
  output _ := y

theorem say_bound (y : Ω) : (say B P r y).Bounded n := fun _ => Nat.zero_le _

theorem say_mass (X : Source B P) (y : Ω) (s : Set Ω) :
    (say B P r y).mass X s = s.indicator (fun _ => (1 : ℝ)) y := by
  rw [sum_event]
  change ∑ _ : PUnit, s.indicator (fun _ => (1 : ℝ)) y = _
  simp

end Report

namespace Plan

/-- `close` in finite implementations of the four tree operations. -/
def close (ρ : Mat (B × P) → Mat M) (k : ℕ) {Q : Report B P Ω r} (hb : Q.Bounded n) :
    Plan Ω r k n ρ where
  A := PUnit
  prob X _ := (Matrix.trace (ρ X)).re
  cost _ := k
  block := .finish (fun _ => 1) (fun _ _ => zero_le_one) (by simp) (fun _ _ => rfl)
    (by intro y hy X hx; simp)
  tail _ := Q
  bound _ z := Nat.add_le_add_left (hb z) _

theorem close_mass (ρ : Mat (B × P) → Mat M) (k : ℕ) {Q : Report B P Ω r}
    (hb : Q.Bounded n) (X : Source B P) (s : Set Ω) :
    (close ρ k hb).mass X s = (Matrix.trace (ρ X.val)).re * Q.mass X s := by
  change ∑ _ : PUnit, (Matrix.trace (ρ X.val)).re * Q.mass X s = _
  simp

variable {R : Type u} [Fintype R] [DecidableEq R] {σ : Mat (B × P) → Mat (P × R)}

/-- `deliver` in finite implementations of the four tree operations. -/
def deliver (room : k < r)
    (C : Plan Ω r (k + 1) n (fun X => channel X (σ X))) :
    Plan Ω r k (n + 1) σ where
  A := C.A
  prob := C.prob
  cost := C.cost
  block := .final room C.block
  tail := C.tail
  bound a z := (C.bound a z).trans (by omega)

theorem deliver_mass (room : k < r)
    (C : Plan Ω r (k + 1) n (fun X => channel X (σ X))) (X : Source B P) (s : Set Ω) :
    (deliver room C).mass X s = C.mass X s := rfl

variable {N G : Type u} [Fintype N] [DecidableEq N] [Fintype G] {m : ℕ}

/-- `sample` in finite implementations of the four tree operations. -/
def sample (K : Fin m → G → Matrix N M ℂ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, w i • (∑ g, (K i g)ᴴ * K i g) = 1)
    (C : ∀ i, Plan Ω r k n (fun X => instrument (K i) (ρ X))) :
    Plan Ω r k n ρ where
  A := Σ i, (C i).A
  prob X z := w z.1 * (C z.1).prob X z.2
  cost z := (C z.1).cost z.2
  block := Laboratory.weighted (Ω := fun i => (C i).A) K w hw ht (fun i => (C i).block)
  tail z := (C z.1).tail z.2
  bound z y := (C z.1).bound z.2 y

theorem sample_mass (K : Fin m → G → Matrix N M ℂ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, w i • (∑ g, (K i g)ᴴ * K i g) = 1)
    (C : ∀ i, Plan Ω r k n (fun X => instrument (K i) (ρ X))) (X : Source B P) (s : Set Ω) :
    (sample K w hw ht C).mass X s = ∑ i, w i * (C i).mass X s := by
  change (∑ z : Σ i, (C i).A, w z.1 * (C z.1).prob X.val z.2 *
    ((C z.1).tail z.2).mass X s) = _
  rw [Fintype.sum_sigma]
  simp only [mass, Finset.mul_sum, mul_assoc]

end Plan
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
