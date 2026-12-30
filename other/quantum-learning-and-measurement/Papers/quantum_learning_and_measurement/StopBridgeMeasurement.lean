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

public import Papers.quantum_learning_and_measurement.StopBridgeSnapshot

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

namespace Snapshot
variable {t : ℕ}

/-- `zeroOp` is given by `Matrix.of fun i j => if i = none then read p b (Option.map σ j) else 0`.
-/
def zeroOp (_he : t = 0) (σ : Label p) (b : Direction p) :
    Matrix (Direction t) (Direction p) ℝ :=
  Matrix.of fun i j => if i = none then read p b (Option.map σ j) else 0

theorem zero_eq (σ : Label p) (b : Direction p) : zeroOp rfl σ b = op σ b := by
  ext (_|i) j
  · simp [zeroOp,op]
  · exact Fin.elim0 i

theorem zero_complete (he : t = 0) (σ : Label p) :
    ∑ b, (zeroOp he σ b)ᵀ * zeroOp he σ b = 1 := by
  subst t
  simpa only [zero_eq] using complete σ

theorem zero_action (he : t = 0) (σ : Label p) (b : Direction p) (j : Direction p) :
    zeroOp he σ b *ᵥ basis j = read p b (Option.map σ j) • basis none := by
  subst t
  rw [zero_eq,action]

/-- `wave` in the companion construction. -/
def wave (a : Counter p) (hp : 0 < p) : Wave a 0 (Direction p) where
  u := entry
  perm _ := Equiv.refl _
  increment := shot (boost a.x)
  delta := boost a.x
  op := zeroOp (Nat.min_zero p)
  nz := nz hp
  unit := unit p
  center := center hp _
  second := second hp _ (fun i => (boost_pos a.x i).le)
  total := a.paid_read.symm
  complete := zero_complete _
  vacuum σ b := zero_action _ _ _ none
  active σ b i := by
    rw [Matrix.mulVec_smul,zero_action,Counter.step_reset]
    have he := nz hp b
    simp only [signalVector,root,Pi.zero_apply,Real.sqrt_zero,zero_smul,add_zero,shot,
      Option.map_some,smul_smul,mul_div_cancel₀ _ he]

end Snapshot

theorem wave_exists (a : Counter p) (hp : 0 < p) (k : ℕ) :
    ∃ (B : Type) (_ : Fintype B), Nonempty (Wave a k B) := by
  rcases Nat.eq_zero_or_pos k with hk|hk
  · subst k
    exact ⟨_,inferInstance,⟨Snapshot.wave a hp⟩⟩
  exact Wave.retain_exists a hp hk

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
