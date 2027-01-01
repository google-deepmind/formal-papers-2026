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

public import Papers.quantum_learning_and_measurement.GatePairGram

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rounding a hybrid bound into a feasible Gram path

Calls and endings have indices in Fin L, starting at zero. A live
pair is indexed by the number of calls already made. The pair at the
last boundary is zero, so no probability can escape the list.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {L : ℕ} {γ : Fin L → Angle} {allowed : Fin L → Prop}

/-- The exact stopping and continuation recursion on one fresh block. -/
structure Plan (γ : Fin L → Angle) (allowed : Fin L → Prop) where
  /-- `Plan.live` has type `Fin (L+1) → Gram`. -/
  live : Fin (L+1) → Gram
  /-- `Plan.stop` has type `Fin L → Gram`. -/
  stop : Fin L → Gram
  /-- `Plan.first` has type `live 0 = Gram.fresh`. -/
  first : live 0 = Gram.fresh
  /-- `Plan.last` has type `live (Fin.last L) = 0`. -/
  last : live (Fin.last L) = 0
  /-- `Plan.split` has type `∀ j, ((live j.castSucc).step (γ j)).Split (stop j) (live j.succ)`.
  -/
  split : ∀ j, ((live j.castSucc).step (γ j)).Split (stop j) (live j.succ)
  /-- `Plan.forbidden` has type `∀ j, ¬ allowed j → stop j = 0`. -/
  forbidden : ∀ j, ¬ allowed j → stop j = 0

/-- Conditions on the comparisons arising from a general test.
The incoming overlap may be smaller after the previous rounding. -/
structure Bounds (γ : Fin L → Angle) (allowed : Fin L → Prop)
    (X : Fin (L + 1) → Gram) (Y : Fin L → Gram) : Prop where
  /-- `Bounds.first` has type `X 0 = Gram.fresh`. -/
  first : X 0 = Gram.fresh
  /-- `Bounds.last` has type `X (Fin.last L) = 0`. -/
  last : X (Fin.last L) = 0
  /-- `Bounds.left` has type `∀ j : Fin L, (X j.castSucc).a = (Y j).a + (X j.succ).a`. -/
  left : ∀ j : Fin L, (X j.castSucc).a = (Y j).a + (X j.succ).a
  /-- `Bounds.right` has type `∀ j : Fin L, (X j.castSucc).b = (Y j).b + (X j.succ).b`. -/
  right : ∀ j : Fin L, (X j.castSucc).b = (Y j).b + (X j.succ).b
  /-- `Bounds.cross` has type `∀ j : Fin L, (X j.castSucc).cut (γ j) ≤ (Y j).c + (X j.succ).c`.
  -/
  cross : ∀ j : Fin L, (X j.castSucc).cut (γ j) ≤ (Y j).c + (X j.succ).c
  /-- `Bounds.forbidden` has type `∀ j, ¬ allowed j → Y j = 0`. -/
  forbidden : ∀ j, ¬ allowed j → Y j = 0

namespace Bounds

variable {X : Fin (L + 1) → Gram} {Y : Fin L → Gram}

theorem advance (h : Bounds γ allowed X Y) (j : Fin L) {G : Gram}
    (hg : G.Covers (X j.castSucc)) :
    ∃ P Q, (G.step (γ j)).Split P Q ∧ P.Covers (Y j) ∧ Q.Covers (X j.succ) :=
  Gram.split_of_le (hg.left.trans (h.left j)) (hg.right.trans (h.right j))
    ((hg.step (γ j)).cross.trans (h.cross j))

theorem round (h : Bounds γ allowed X Y) :
    ∃ p : Plan γ allowed, (∀ j, (p.live j).Covers (X j)) ∧
      (∀ j, (p.stop j).Covers (Y j)) := by
  classical
  have partialPath (k : Fin (L+1)) :
      ∃ (R : Fin (L+1) → Gram) (P : Fin L → Gram), R 0 = Gram.fresh ∧
        (∀ i ≤ k, (R i).Covers (X i)) ∧
        ∀ j : Fin L, j.val < k.val →
          ((R j.castSucc).step (γ j)).Split (P j) (R j.succ) ∧ (P j).Covers (Y j) := by
    induction k using Fin.induction with
    | zero =>
      refine ⟨X,fun _ => 0,h.first,fun i _ => Gram.Covers.refl _,?_⟩
      intro j hj
      exact absurd hj (Nat.not_lt_zero _)
    | succ j ih =>
      obtain ⟨R,P,hr,hx,hy⟩ := ih
      obtain ⟨B,C,hs,hb,hc⟩ := h.advance j (hx j.castSucc le_rfl)
      refine ⟨Function.update R j.succ C,Function.update P j B,?_,?_,?_⟩
      · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm,hr]
      · intro i hi
        by_cases he : i = j.succ
        · rw [he,Function.update_self]; exact hc
        · rw [Function.update_of_ne he]
          exact hx i (Fin.le_castSucc_iff.mpr (lt_of_le_of_ne hi he))
      · intro i hi
        have hij : i ≤ j := Nat.le_of_lt_succ hi
        rw [Function.update_of_ne (Fin.castSucc_lt_succ_iff.mpr hij).ne]
        by_cases he : i = j
        · rw [he,Function.update_self,Function.update_self]; exact ⟨hs,hb⟩
        · rw [Function.update_of_ne he,Function.update_of_ne (mt Fin.succ_inj.mp he)]
          exact hy i (show i < j from lt_of_le_of_ne hij he)
  obtain ⟨R,P,hr,hx,hy⟩ := partialPath (Fin.last L)
  have hv (i) := hx i (Fin.le_last i)
  have hw (j : Fin L) := hy j j.isLt
  have hz (j : Fin L) (hj : ¬ allowed j) : P j = 0 :=
    Gram.Covers.zero (h.forbidden j hj ▸ (hw j).2)
  have hl : R (Fin.last L) = 0 := Gram.Covers.zero (h.last ▸ hv (Fin.last L))
  exact ⟨⟨R,P,hr,hl,fun j => (hw j).1,hz⟩,hv,fun j => (hw j).2⟩

end Bounds

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
