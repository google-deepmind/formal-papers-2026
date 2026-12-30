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

public import Papers.quantum_learning_and_measurement.StopBridgeTimelineHistory

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge.Timeline
open StopHull StopTail Prices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m n k i j : ℕ} {F : Set (List ℕ)} {t u : Tree} {d : Choices} {c : ℕ → Tree}
  {a : ℕ → Gate E} {v : E} {p q : ℕ → ℝ} {D : Finset ℕ}
variable {l r : List ℕ}
open MeasurablePolicy.Secant.Menu (Available CompactMenus)
open MeasurablePolicy.Secant.Menu.Ordered.Feed (Realizable laboratory)
variable [FiniteDimensional ℝ E] {b : ℕ → Menu E} {g : E →L[ℝ] ℝ}
/-- Abbreviation for `ℕ × ℕ`. -/
abbrev Interval := ℕ × ℕ

/-- `route` in the companion construction. -/
def route : ℕ → List ℕ → List Interval
  | _,[] => []
  | k,i::l => (k,i) :: route (k+i) l

theorem durations (k : ℕ) (l : List ℕ) : (route k l).map Prod.snd = l := by
  induction l generalizing k with
  | nil => rfl
  | cons i l ih => rw [route,List.map_cons,ih]

theorem route_after (k : ℕ) (l r : List ℕ) :
    route k (l ++ r) = route k l ++ route (k+l.sum) r := by
  induction l generalizing k with
  | nil => simp [route]
  | cons i l ih => simp only [List.cons_append,route,ih,List.sum_cons,Nat.add_assoc]

/-- `segments` has type `Segment E` in the companion construction. -/
def segments (b : ℕ → Menu E) (z : Interval) : Segment E :=
  ⟨max 1 z.2, by omega,fun j => b (z.1+j)⟩

theorem available (h : ∀ j, Available E (b j)) : CompactMenus (segments b) :=
  fun z j _ => h (z.1+j)

/-- `schedule` in the companion construction. -/
def schedule (k : ℕ) (h : Family m F) : Declared.Schedules Interval where
  paths := route k '' F
  finite := by
    obtain ⟨t,rfl⟩ := h.realized
    exact t.finite.image _
  inhabited := h.active.image _

/-- `cost` in the companion construction. -/
def cost (b : ℕ → Menu E) (v : E) : ℕ → List ℕ → ℝ
  | _,[] => 0
  | k,i::l => (∑ j ∈ range i, (b (k+j)).width v)^2 + cost b v (k+i) l

theorem priced (b : ℕ → Menu E) (v : E) (k : ℕ) (hl : ∀ i ∈ l, 0 < i) :
    Declared.cost (Declared.price (segments b) v) (route k l) = cost b v k l := by
  induction l generalizing k with
  | nil => simp [cost,route,Declared.cost]
  | cons i l ih =>
    have hh := List.forall_mem_cons.mp hl
    rw [route,cost]
    change (segments b (k,i)).width v ^ 2 +
      Declared.cost (Declared.price (segments b) v) (route (k+i) l) = _
    rw [ih _ hh.2,Segment.width]
    simp only [segments,max_eq_right (show 1 ≤ i from hh.1)]

end QuantumLearning.StopBridge.Timeline
end

end Papers.quantum_learning_and_measurement
