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

public import Papers.quantum_learning_and_measurement.BlockDynamics

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite protocols with reported outputs

The finite classical transcript is internal. A report is an arbitrary
function of that transcript into a common output space, which itself
need not be finite. A plan allows one unfinished initial block.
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

/-- A complete finite survey with a report. -/
structure Report (B P : Type u) [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
    (Ω : Type v) (r : ℕ) where
  /-- `Report.A` has type `Type`. -/
  A : Type
  [fin : Fintype A]
  /-- `Report.prob` has type `Mat (B × P) → A → ℝ`. -/
  prob : Mat (B × P) → A → ℝ
  /-- `Report.cost` has type `A → ℕ`. -/
  cost : A → ℕ
  /-- `Report.run` has type `Survey B P r prob cost`. -/
  run : Survey B P r prob cost
  /-- `Report.output` has type `A → Ω`. -/
  output : A → Ω

attribute [instance] Report.fin

namespace Report

/-- `event` has type `Finset R.A` in finite protocols with reported outputs. -/
def event (R : Report B P Ω r) (s : Set Ω) : Finset R.A := by
  classical
  exact univ.filter fun a => R.output a ∈ s

/-- `mass` is given by `∑ a ∈ R.event s, R.prob X.val a`. -/
def mass (R : Report B P Ω r) (X : Source B P) (s : Set Ω) :=
  ∑ a ∈ R.event s, R.prob X.val a

/-- `Bounded` is given by `∀ a, R.cost a ≤ n`. -/
def Bounded (R : Report B P Ω r) (n : ℕ) := ∀ a, R.cost a ≤ n

theorem degree (R : Report B P Ω r) (hc : R.Bounded n) (s : Set Ω) :
    Degree n (fun X : Source B P => (R.mass X s : ℂ)) :=
  R.run.event hc _

theorem sum_event (R : Report B P Ω r) (X : Source B P) (s : Set Ω) :
    R.mass X s = ∑ a, s.indicator (fun _ => R.prob X.val a) (R.output a) := by
  classical
  simp [mass, event, sum_filter, Set.indicator]

end Report

/-- A finite laboratory from a given node, followed by a fresh survey
selected by its complete transcript. -/
structure Plan (Ω : Type v) (r k n : ℕ) (ρ : Mat (B × P) → Mat M) where
  /-- `Plan.A` has type `Type`. -/
  A : Type
  [fin : Fintype A]
  /-- `Plan.prob` has type `Mat (B × P) → A → ℝ`. -/
  prob : Mat (B × P) → A → ℝ
  /-- `Plan.cost` has type `A → ℕ`. -/
  cost : A → ℕ
  /-- `Plan.block` has type `Laboratory r prob cost k univ ρ`. -/
  block : Laboratory r prob cost k univ ρ
  /-- `Plan.tail` has type `A → Report B P Ω r`. -/
  tail : A → Report B P Ω r
  /-- `Plan.bound` has type `∀ a z, cost a + (tail a).cost z ≤ k + n`. -/
  bound : ∀ a z, cost a + (tail a).cost z ≤ k + n

attribute [instance] Plan.fin

namespace Plan

/-- `mass` is given by `∑ a, C.prob X.val a * (C.tail a).mass X s`. -/
def mass (C : Plan Ω r k n ρ) (X : Source B P) (s : Set Ω) :=
  ∑ a, C.prob X.val a * (C.tail a).mass X s

variable {σ : Mat M}

/-- `launch` in finite protocols with reported outputs. -/
def launch (C : Plan Ω r 0 n (fun _ : Mat (B × P) => σ)) (hp : 0 ≤ σ)
    (ht : Matrix.trace σ = 1) : Report B P Ω r where
  A := Σ a, (C.tail a).A
  prob X z := C.prob X z.1 * (C.tail z.1).prob X z.2
  cost z := C.cost z.1 + (C.tail z.1).cost z.2
  run := .step hp ht C.block (fun a => (C.tail a).prob)
    (fun a => (C.tail a).cost) (fun a => (C.tail a).run)
  output z := (C.tail z.1).output z.2

theorem launch_bound (C : Plan Ω r 0 n (fun _ : Mat (B × P) => σ)) (hp : 0 ≤ σ)
    (ht : Matrix.trace σ = 1) : (C.launch hp ht).Bounded n := by
  intro z
  change C.cost z.1 + (C.tail z.1).cost z.2 ≤ n
  simpa only [zero_add] using C.bound z.1 z.2

theorem launch_mass (C : Plan Ω r 0 n (fun _ : Mat (B × P) => σ)) (hp : 0 ≤ σ)
    (ht : Matrix.trace σ = 1) (X : Source B P) (s : Set Ω) :
    (C.launch hp ht).mass X s = C.mass X s := by
  classical
  rw [Report.sum_event, mass]
  change (∑ z : Σ a, (C.tail a).A, s.indicator (fun _ => C.prob X.val z.1 *
    (C.tail z.1).prob X.val z.2) ((C.tail z.1).output z.2)) = _
  rw [Fintype.sum_sigma]
  simp only [Report.sum_event, Finset.mul_sum, Set.indicator,
    mul_ite, mul_zero]

end Plan
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
