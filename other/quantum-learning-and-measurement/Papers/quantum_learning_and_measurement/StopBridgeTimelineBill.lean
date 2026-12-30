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

public import Papers.quantum_learning_and_measurement.StopBridgeTimelineAtom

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
/-- `charge` is given by `(∑ j ∈ range i, (b (k+j)).width v) ^ 2 + preset b (k+i) (m-i) (suffixes
F i) v`. -/
def charge (b : ℕ → Menu E) (k m : ℕ) (F : Set (List ℕ)) (v : E) (i : ℕ) :=
  (∑ j ∈ range i, (b (k+j)).width v) ^ 2 +
    preset b (k+i) (m-i) (suffixes F i) v

theorem first (h : Family m F) (hm : 0 < m) :
    IsGreatest (charge b k m F v '' possible m F) (preset b k m F v) := by
  have hb := best b k v h
  constructor
  · obtain ⟨l,hl,he⟩ := hb.1
    cases l with
    | nil => exact (h.no_nil hm hl).elim
    | cons i l =>
      have hs : l ∈ suffixes F i := hl
      have hc := best b (k+i) v (h.child ⟨l,hs⟩).2.2
      refine ⟨i,(mem h).mpr ⟨l,hl⟩,le_antisymm ?_ ?_⟩
      · obtain ⟨r,hr,hh⟩ := hc.1
        rw [charge,← hh]
        exact hb.2 ⟨i::r,hr,rfl⟩
      rw [← he,cost,charge]
      exact add_le_add le_rfl (hc.2 ⟨l,hs,rfl⟩)
  rintro _ ⟨i,hi,rfl⟩
  have hc := best b (k+i) v (h.child (i:=i) ((mem h).mp hi)).2.2
  obtain ⟨l,hl,he⟩ := hc.1
  rw [charge,← he]
  exact hb.2 ⟨i::l,hl,rfl⟩

theorem completed (h : Family 0 F) : preset b k 0 F v = 0 := by
  obtain ⟨l,hl,he⟩ := (best b k v h).1
  rw [h.empty] at hl
  rw [← he,show l = [] from hl,cost]

end QuantumLearning.StopBridge.Timeline
end

end Papers.quantum_learning_and_measurement
