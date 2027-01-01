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

public import Papers.quantum_learning_and_measurement.ResetBridgeRotation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A menu with two possible endings and a single arbitrary split
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


/-- Fields of `Window` for A menu with two possible endings and a single arbitrary split: `γ`,
`J`, `B`, `short`, `extra`. -/
structure Window where
  /-- `Window.γ` has type `Angle`. -/
  γ : Angle
  /-- `Window.J` has type `ℕ`. -/
  J : ℕ
  /-- `Window.B` has type `ℕ`. -/
  B : ℕ
  /-- `Window.short` has type `0 < J`. -/
  short : 0 < J
  /-- `Window.extra` has type `0 < B`. -/
  extra : 0 < B

namespace Window
variable (w : Window)
variable {S T G : Gram}

/-- `L` is given by `w.J+w.B`. -/
def L := w.J+w.B
lemma lt : w.J < w.L := Nat.lt_add_of_pos_right w.extra
lemma positive : 0 < w.L := w.short.trans w.lt

/-- `early` is given by `⟨w.J-1,lt_of_le_of_lt (Nat.sub_le _ _) w.lt⟩`. -/
def early : Fin w.L := ⟨w.J-1,lt_of_le_of_lt (Nat.sub_le _ _) w.lt⟩
/-- `late` has type `Fin w.L` in A menu with two possible endings and a single arbitrary split. -/
def late : Fin w.L := ⟨w.L-1,Nat.sub_lt w.positive (by decide)⟩

lemma early_succ : w.early.val + 1 = w.J := Nat.sub_add_cancel w.short
lemma late_succ : w.late.val + 1 = w.L := Nat.sub_add_cancel w.positive
lemma ordered : w.early < w.late := by
  have h := w.lt
  have h₁ := w.early_succ
  have h₂ := w.late_succ
  omega

lemma early_iff (i : Fin w.L) : i = w.early ↔ i.val+1 = w.J :=
  ⟨fun h => h ▸ w.early_succ,fun h => Fin.ext (Nat.succ.inj (h.trans w.early_succ.symm))⟩

lemma late_iff (i : Fin w.L) : i = w.late ↔ i.val+1 = w.L :=
  ⟨fun h => h ▸ w.late_succ,fun h => Fin.ext (Nat.succ.inj (h.trans w.late_succ.symm))⟩

/-- `menu` is given by `⟨w.L,fun _ => w.γ,{i | i = w.early ∨ i = w.late},⟨w.early,Or.inl
rfl⟩⟩`. -/
def menu : Menu :=
  ⟨w.L,fun _ => w.γ,{i | i = w.early ∨ i = w.late},⟨w.early,Or.inl rfl⟩⟩

/-- `opening` is given by `Gram.fresh.calls w.γ w.J`. -/
def opening := Gram.fresh.calls w.γ w.J

/-- `live` is given by `if k.val < w.J then Gram.fresh.calls w.γ k.val else if k.val < w.L then
T.calls w.γ (k.val-w.J) else 0`. -/
def live (T : Gram) (k : Fin (w.L + 1)) :=
  if k.val < w.J then Gram.fresh.calls w.γ k.val
  else if k.val < w.L then T.calls w.γ (k.val-w.J) else 0

/-- `stop` is given by `if i = w.early then S else if i = w.late then T.calls w.γ w.B else 0`. -/
def stop (S T : Gram) (i : Fin w.L) :=
  if i = w.early then S else if i = w.late then T.calls w.γ w.B else 0

lemma live_initial (T : Gram) : w.live T 0 = Gram.fresh := by
  simp only [live,Fin.val_zero,ite_eq_left w.short,Gram.calls]

lemma live_terminal (T : Gram) : w.live T (Fin.last w.L) = 0 := by
  simp only [live,Fin.val_last,ite_eq_right w.lt.not_gt,lt_self_iff_false,ite_false]

lemma step (h : w.opening.Split S T) (i : Fin w.L) :
    ((w.live T i.castSucc).step w.γ).Split (w.stop S T i) (w.live T i.succ) := by
  have ht := w.lt
  have hi := i.isLt
  simp only [live,stop,w.early_iff,w.late_iff,Fin.val_castSucc,Fin.val_succ]
  rcases lt_trichotomy (i.val+1) w.J with hj|hj|hj
  · rw [ite_eq_left (by omega : i.val < w.J),ite_eq_right hj.ne,
      ite_eq_right (by omega : i.val+1 ≠ w.L),ite_eq_left hj,Gram.calls]
    exact zero_split _
  · rw [ite_eq_left (by omega : i.val < w.J),ite_eq_left hj,ite_eq_right hj.not_lt,
      ite_eq_left (by omega : i.val+1 < w.L),hj,Nat.sub_self,Gram.calls]
    have he : (Gram.fresh.calls w.γ i.val).step w.γ = w.opening := by
      unfold opening
      rw [← hj,Gram.calls]
    rwa [he]
  · rw [ite_eq_right (by omega : ¬ i.val < w.J),ite_eq_left hi,
      ite_eq_right hj.ne',ite_eq_right hj.not_gt]
    rcases Nat.lt_or_eq_of_le hi with he|he
    · rw [ite_eq_right he.ne,ite_eq_left he,
        show i.val+1-w.J = i.val-w.J+1 by omega,Gram.calls]
      exact zero_split _
    · rw [ite_eq_left he,ite_eq_right he.not_lt]
      have hb : w.B = i.val-w.J+1 := by unfold L at he; omega
      rw [hb,Gram.calls]
      exact split_zero _

/-- `plan` in A menu with two possible endings and a single arbitrary split. -/
def plan (h : w.opening.Split S T) : w.menu.Path where
  live := w.live T
  stop := w.stop S T
  first := w.live_initial T
  last := w.live_terminal T
  split := w.step h
  forbidden := by
    intro (i : Fin w.L) hi
    rw [stop,ite_eq_right (fun he => hi (Or.inl he)),ite_eq_right (fun he => hi (Or.inr he))]

lemma plan_early (h : w.opening.Split S T) : (w.plan h).stop w.early = S :=
  ite_eq_left rfl

lemma plan_late (h : w.opening.Split S T) :
    (w.plan h).stop w.late = T.calls w.γ w.B := by
  change w.stop S T w.late = _
  rw [stop,ite_eq_right w.ordered.ne',ite_eq_left rfl]

end Window
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
