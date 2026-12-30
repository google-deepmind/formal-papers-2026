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

public import Papers.quantum_learning_and_measurement.ResetBridgeWindow

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Every path in a two-ending menu has the single-split form
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Window
variable (w : Window)
variable {S T G : Gram}


/-- Abbreviation for `@Plan w.L (fun _ => w.γ) (fun i => i = w.early ∨ i = w.late)`. -/
abbrev Path := @Plan w.L (fun _ => w.γ) (fun i => i = w.early ∨ i = w.late)

variable (p : w.Path)

lemma prior_live (k : Fin (w.L + 1)) (hk : k.val < w.J) :
    p.live k = Gram.fresh.calls w.γ k.val := by
  induction k using Fin.induction with
  | zero => exact p.first
  | succ i ih =>
    have hi : ¬ w.menu.allowed i := by
      have h := w.lt
      change ¬ (i = w.early ∨ i = w.late)
      rw [w.early_iff,w.late_iff]
      rw [Fin.val_succ] at hk
      omega
    rw [← (p.split i).no_left (p.forbidden i hi),ih (Nat.lt_of_succ_lt hk)]
    rfl

lemma middle_live (k : Fin (w.L + 1)) (hk : w.J ≤ k.val) (hl : k.val < w.L) :
    p.live k = (p.live w.early.succ).calls w.γ (k.val-w.J) := by
  induction k using Fin.induction with
  | zero =>
    have h := w.short
    rw [Fin.val_zero] at hk
    omega
  | succ i ih =>
    rw [Fin.val_succ] at hk hl ⊢
    rcases hk.eq_or_lt with h|h
    · rw [show i = w.early from (w.early_iff i).mpr h.symm,w.early_succ,
        Nat.sub_self,Gram.calls]
    · have hi : ¬ w.menu.allowed i := by
        change ¬ (i = w.early ∨ i = w.late)
        rw [w.early_iff,w.late_iff]
        omega
      rw [← (p.split i).no_left (p.forbidden i hi),ih (by simpa using h) i.isLt,
        show i.val+1-w.J = i.val-w.J+1 by omega,Gram.calls]
      rfl

theorem path_split :
    w.opening.Split (p.stop w.early) (p.live w.early.succ) ∧
    p.stop w.late = (p.live w.early.succ).calls w.γ w.B := by
  have h₁ := w.early_succ
  have h₂ := w.late_succ
  constructor
  · have he : (p.live w.early.castSucc).step (w.menu.γ w.early) = w.opening := by
      rw [w.prior_live p w.early.castSucc (show w.early.val < w.J by omega)]
      unfold opening
      rw [← h₁,Gram.calls]
      rfl
    rw [← he]
    exact p.split _
  · have he : p.live w.late.succ = 0 := by
      have he' : w.late.succ = Fin.last w.L := Fin.ext h₂
      rw [he']
      exact p.last
    have hl : w.J ≤ w.late.val := by have h := w.lt; omega
    have hb : w.B = w.late.val-w.J+1 := by unfold L at h₂; omega
    rw [← (p.split w.late).no_right he,w.middle_live p w.late.castSucc hl w.late.isLt,
      hb,Gram.calls]
    rfl

end Window
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
