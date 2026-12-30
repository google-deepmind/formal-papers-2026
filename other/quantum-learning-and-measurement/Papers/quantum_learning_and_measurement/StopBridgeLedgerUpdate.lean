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

public import Papers.quantum_learning_and_measurement.StopBridgeLedger

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

namespace Ledger
variable {a : Counter p} {H B : Type} [Fintype H] [Fintype B]
  (l : Ledger a H) {k : ℕ} (w : Wave a k B)

theorem conditional (h : H) (i j : Fin p) :
    (∑ b : B, amp l.u w.u ⟨h,b⟩ ^ 2 * l.update w ⟨h,b⟩ i * l.update w ⟨h,b⟩ j) =
      l.u h ^ 2 * l.report h i * l.report h j +
        if i = j then l.u h ^ 2 * w.delta (l.perm h i) else 0 := by
  have he (b : B) :
      amp l.u w.u ⟨h,b⟩ ^ 2 * l.update w ⟨h,b⟩ i * l.update w ⟨h,b⟩ j =
      l.u h ^ 2 * l.report h i * l.report h j * w.u b ^ 2 +
      l.u h ^ 2 * l.report h j * (w.u b ^ 2 * w.increment b (l.perm h i)) +
      l.u h ^ 2 * l.report h i * (w.u b ^ 2 * w.increment b (l.perm h j)) +
      l.u h ^ 2 * (w.u b ^ 2 * w.increment b (l.perm h i) * w.increment b (l.perm h j)) := by
    simp only [amp,update]
    ring
  simp only [he,sum_add_distrib,← Finset.mul_sum,w.unit,w.center,w.second,mul_one,mul_zero,
    add_zero,Equiv.apply_eq_iff_eq,mul_ite]

theorem amp_second (i j : Fin p) :
    ∑ b, amp l.u w.u b ^ 2 * l.update w b i * l.update w b j =
      if i = j then (a.step k).paid / (p:ℝ) else 0 := by
  rw [Fintype.sum_sigma]
  simp only [l.conditional w,sum_add_distrib,l.second,Finset.sum_ite_irrel,l.uniform w.delta,
    w.total,sum_const_zero]
  split <;> ring

/-- `extend` in the companion construction. -/
def extend : Ledger (a.step k) (Σ _ : H, B) where
  u := amp l.u w.u
  perm := l.permute w
  report := l.update w
  nz b := mul_ne_zero (l.nz b.1) (w.nz b.2)
  unit := l.amp_unit w
  uniform := l.amp_uniform w
  center := l.amp_center w
  second := l.amp_second w

end Ledger
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
