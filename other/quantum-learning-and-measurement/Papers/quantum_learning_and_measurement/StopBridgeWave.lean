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

public import Papers.quantum_learning_and_measurement.StopBridgeFilterBank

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

/-- `Counter.paid` is given by `a.info - ∑ i, a.x i`. -/
def Counter.paid (a : Counter p) : ℝ := a.info - ∑ i, a.x i

theorem Counter.paid_kept (a : Counter p) {k : ℕ} (h : 0 < min p k) :
    (a.step k).paid = a.paid := by
  rw [paid,paid,step_info]
  change a.info + gain a.x - ∑ i, a.next k i = _
  rw [a.next_total k h]
  ring

theorem Counter.paid_read (a : Counter p) :
    (a.step 0).paid - a.paid = ∑ i, boost a.x i := by
  rw [paid,paid,step_info,step_reset,boost_total a.sorted.nonneg]
  simp
  ring

/-- `signalVector` is given by `root x (σ i) • ((Wire.embed ht σ)ᵀ *ᵥ basis (some i))`. -/
def signalVector {t : ℕ} (ht : t ≤ p) (x : Profile p) (σ : Label p) (i : Fin p) :=
  root x (σ i) • ((Wire.embed ht σ)ᵀ *ᵥ basis (some i))

/-- A query ends in either a compression label or a real readout.
The instrument records only the additional score in the ordered coordinates. -/
structure Wave (a : Counter p) (k : ℕ) (B : Type) [Fintype B] where
  /-- `Wave.u` has type `B → ℝ`. -/
  u : B → ℝ
  /-- `Wave.perm` has type `B → Label p`. -/
  perm : B → Label p
  /-- `Wave.increment` has type `B → Profile p`. -/
  increment : B → Profile p
  /-- `Wave.delta` has type `Profile p`. -/
  delta : Profile p
  /-- `Wave.op` has type `Label p → B → Matrix (Direction (min p k)) (Direction p) ℝ`. -/
  op : Label p → B → Matrix (Direction (min p k)) (Direction p) ℝ
  /-- `Wave.nz` has type `∀ b, u b ≠ 0`. -/
  nz : ∀ b, u b ≠ 0
  /-- `Wave.unit` has type `∑ b, u b ^ 2 = 1`. -/
  unit : ∑ b, u b ^ 2 = 1
  /-- `Wave.center` has type `∀ i, ∑ b, u b ^ 2 * increment b i = 0`. -/
  center : ∀ i, ∑ b, u b ^ 2 * increment b i = 0
  /-- `Wave.second` in the companion construction. -/
  second : ∀ i j, ∑ b, u b ^ 2 * increment b i * increment b j =
    if i = j then delta i else 0
  /-- `Wave.total` has type `∑ i, delta i = (a.step k).paid - a.paid`. -/
  total : ∑ i, delta i = (a.step k).paid - a.paid
  /-- `Wave.complete` has type `∀ σ, ∑ b, (op σ b)ᵀ * op σ b = 1`. -/
  complete : ∀ σ, ∑ b, (op σ b)ᵀ * op σ b = 1
  /-- `Wave.vacuum` has type `∀ σ b, op σ b *ᵥ basis none = u b • basis none`. -/
  vacuum : ∀ σ b, op σ b *ᵥ basis none = u b • basis none
  /-- `Wave.active` in the companion construction. -/
  active : ∀ σ b i, op σ b *ᵥ (root (boost a.x) (σ i) • basis (some i)) =
    u b • (increment b (σ i) • basis none +
      signalVector (min_le_left p k) (a.step k).x (σ.trans (perm b)) i)

namespace Wave
variable {a : Counter p} {k : ℕ} {B : Type} [Fintype B]

/-- `retain` in the companion construction. -/
def retain (hk : 0 < min p k) (L : Lottery (a.step k).x (boost a.x) B) :
    Wave a k B where
  u := L.weight
  perm := L.label
  increment _ := 0
  delta := 0
  op := L.kraus (min_le_left p k)
  nz b := (L.positive b).ne'
  unit := L.unit
  center i := by simp
  second i j := by simp
  total := by simp [a.paid_kept hk]
  complete σ := L.complete _ σ (a.step k).sorted (boost_pos _) (a.step_support _)
  vacuum σ b := L.vacuum _ _ _
  active σ b i := by
    rw [L.active _ _ (boost_pos _),Pi.zero_apply,zero_smul,zero_add]
    rfl

theorem retain_exists (a : Counter p) (hp : 0 < p) (hk : 0 < k) :
    ∃ (B : Type) (_ : Fintype B), Nonempty (Wave a k B) := by
  obtain ⟨B,hB,⟨L⟩⟩ := a.lottery hk
  exact ⟨B,hB,⟨retain (lt_min hp hk) L⟩⟩

end Wave
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
