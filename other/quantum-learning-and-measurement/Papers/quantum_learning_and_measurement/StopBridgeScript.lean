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

public import Papers.quantum_learning_and_measurement.StopBridgeLedgerUpdate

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


/-- Abbreviation for `Σ _ : H, B`. -/
abbrev Branch (H B : Type) := Σ _ : H, B

/-- A controller in real coordinates. Its physical interpretations on a
general unitary family and on the star use the same decision matrices. -/
inductive Script (p : ℕ) : List ℕ → {t : ℕ} → {H : Type} → [Fintype H] →
    (H → ℝ) → (H → Fin p → Direction t → ℝ) → Prop
  | start {H : Type} [Fintype H] (u : H → ℝ) (hn : ∑ h, u h^2 = 1) :
      Script p [] (t:=0) u 0
  | add {ks : List ℕ} {k t s : ℕ} {H B : Type} [Fintype H] [Fintype B]
      {u : H → ℝ} {b : H → Fin p → Direction t → ℝ}
      {u' : Branch H B → ℝ} {b' : Branch H B → Fin p → Direction s → ℝ}
      (old : Script p ks u b)
      (Q : H → Matrix (Direction p) (Direction t) ℝ)
      (P : H → B → Matrix (Direction s) (Direction p) ℝ)
      (hs : s ≤ k)
      (hq : ∀ h, (Q h)ᵀ * Q h = 1)
      (hc : ∀ h, ∑ j, (P h j)ᵀ * P h j = 1)
      (he : ∀ h, Q h *ᵥ basis none = basis none)
      (hv : ∀ h j, P h j *ᵥ (u h • basis none) = u' ⟨h,j⟩ • basis none)
      (hd : ∀ h j i, P h j *ᵥ (u h • basis (some i) + Q h *ᵥ b h i) = b' ⟨h,j⟩ i) :
      Script p (ks ++ [k]) u' b'

namespace Ledger
variable {a : Counter p} {H B : Type} [Fintype H] [Fintype B] {k t : ℕ}
  (l : Ledger a H) (ht : t ≤ p) (w : Wave a k B)

/-- `tangent` is given by `l.u h • (l.report h i • basis none + signalVector ht a.x (l.perm h)
i)`. -/
def tangent (h : H) (i : Fin p) : Direction t → ℝ :=
  l.u h • (l.report h i • basis none + signalVector ht a.x (l.perm h) i)

theorem augmented (hs : Supported a.x t) (h : H) (i : Fin p) :
    l.u h • basis (some i) + Wire.embed ht (l.perm h) *ᵥ l.tangent ht h i =
      l.u h • (l.report h i • basis none + root (boost a.x) (l.perm h i) • basis (some i)) := by
  rw [tangent,Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_smul,Wire.empty_up,
    signalVector,Wire.scale_through _ _ hs,root_boost,add_smul,one_smul]
  simp only [smul_add]
  abel

theorem forward_vacuum (h : H) (j : B) :
    w.op (l.perm h) j *ᵥ (l.u h • basis none) =
      (l.extend w).u ⟨h,j⟩ • basis none := by
  rw [Matrix.mulVec_smul,w.vacuum,smul_smul]
  rfl

theorem forward_signal (hs : Supported a.x t) (h : H) (j : B) (i : Fin p) :
    w.op (l.perm h) j *ᵥ
      (l.u h • basis (some i) + Wire.embed ht (l.perm h) *ᵥ l.tangent ht h i) =
    (l.extend w).tangent (min_le_left p k) ⟨h,j⟩ i := by
  rw [l.augmented ht hs,Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_smul,w.vacuum,
    w.active]
  simp only [tangent,extend,amp,permute,update,add_smul,smul_add,smul_smul]
  rw [mul_comm (l.report _ _),← mul_assoc,← mul_assoc]
  abel

theorem upgrade {ks : List ℕ} (hs : Supported a.x t)
    (hx : Script p ks l.u (l.tangent ht)) :
    Script p (ks ++ [k]) (l.extend w).u ((l.extend w).tangent (min_le_left p k)) :=
  .add hx (fun h => Wire.embed ht (l.perm h)) (fun h => w.op (l.perm h))
    (min_le_right _ _) (fun _ => Wire.isometry _ _) (fun _ => w.complete _)
    (fun _ => Wire.empty_up _ _) (l.forward_vacuum w) (l.forward_signal ht w hs)

end Ledger
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
