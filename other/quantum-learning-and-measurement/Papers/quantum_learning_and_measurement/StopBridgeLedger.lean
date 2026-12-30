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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasurement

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

/-- Fields of `Ledger` for the companion construction: `u`, `perm`, `report`, `nz`, `unit`,
`uniform`, `center`, `second`. -/
structure Ledger (a : Counter p) (H : Type) [Fintype H] where
  /-- `Ledger.u` has type `H → ℝ`. -/
  u : H → ℝ
  /-- `Ledger.perm` has type `H → Label p`. -/
  perm : H → Label p
  /-- `Ledger.report` has type `H → Profile p`. -/
  report : H → Profile p
  /-- `Ledger.nz` has type `∀ h, u h ≠ 0`. -/
  nz : ∀ h, u h ≠ 0
  /-- `Ledger.unit` has type `∑ h, u h ^ 2 = 1`. -/
  unit : ∑ h, u h ^ 2 = 1
  /-- `Ledger.uniform` in the companion construction. -/
  uniform : ∀ (f : Profile p) (i : Fin p),
    ∑ h, u h ^ 2 * f (perm h i) = (∑ j, f j) / (p:ℝ)
  /-- `Ledger.center` has type `∀ i, ∑ h, u h ^ 2 * report h i = 0`. -/
  center : ∀ i, ∑ h, u h ^ 2 * report h i = 0
  /-- `Ledger.second` in the companion construction. -/
  second : ∀ i j, ∑ h, u h ^ 2 * report h i * report h j =
    if i = j then a.paid / (p:ℝ) else 0

namespace Ledger

/-- `initial` has type `Ledger (Counter.initial p) (Fin p)` in the companion construction. -/
def initial (hp : 0 < p) : Ledger (Counter.initial p) (Fin p) := by
  letI : NeZero p := ⟨hp.ne'⟩
  refine ⟨fun _ => Real.sqrt (1 / (p:ℝ)),fun h => Equiv.addRight h,fun _ => 0,
    fun _ => by positivity,?_,?_,?_,?_⟩
  · rw [sum_const,card_fin,nsmul_eq_mul,Real.sq_sqrt (by positivity)]
    field_simp
  · intro f i
    rw [← Finset.mul_sum,Real.sq_sqrt (by positivity)]
    change _ * (∑ h, f (Equiv.addLeft i h)) = _
    rw [Equiv.sum_comp]
    ring
  · simp
  · simp [Counter.paid,Counter.initial]

variable {a : Counter p} {H B : Type} [Fintype H] [Fintype B]
  (l : Ledger a H) {k : ℕ} (w : Wave a k B)

/-- `amp` is given by `u b.1 * v b.2`. -/
def amp (u : H → ℝ) (v : B → ℝ) (b : Σ _ : H, B) := u b.1 * v b.2
/-- `permute` is given by `(l.perm b.1).trans (w.perm b.2)`. -/
def permute (b : Σ _ : H, B) := (l.perm b.1).trans (w.perm b.2)
/-- `update` is given by `l.report b.1 i + w.increment b.2 (l.perm b.1 i)`. -/
def update (b : Σ _ : H, B) (i : Fin p) := l.report b.1 i + w.increment b.2 (l.perm b.1 i)

theorem amp_unit : ∑ b, amp l.u w.u b ^ 2 = 1 := by
  rw [Fintype.sum_sigma]
  simp only [amp,mul_pow,← Finset.mul_sum,w.unit,mul_one,l.unit]

theorem amp_uniform (f : Profile p) (i : Fin p) :
    ∑ b, amp l.u w.u b ^ 2 * f (l.permute w b i) = (∑ j, f j) / (p:ℝ) := by
  rw [Fintype.sum_sigma,sum_comm]
  have he (b : B) : ∑ h, amp l.u w.u ⟨h,b⟩ ^ 2 * f (l.permute w ⟨h,b⟩ i) =
      w.u b ^ 2 * ((∑ j, f j) / (p:ℝ)) := by
    have hh := l.uniform (fun j => f (w.perm b j)) i
    rw [Equiv.sum_comp] at hh
    rw [← hh,Finset.mul_sum]
    refine sum_congr rfl fun h _ => ?_
    simp only [amp,permute,Equiv.trans_apply]
    ring
  simp only [he,← Finset.sum_mul,w.unit,one_mul]

theorem amp_center (i : Fin p) :
    ∑ b, amp l.u w.u b ^ 2 * l.update w b i = 0 := by
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ (l.center i)
  refine sum_congr rfl fun h _ => ?_
  simp only [amp,update,mul_pow,mul_assoc,← Finset.mul_sum]
  simp only [mul_add,sum_add_distrib,← Finset.sum_mul,w.center,w.unit,one_mul,add_zero]

end Ledger
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
