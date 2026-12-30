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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewQuantum
public import Papers.quantum_learning_and_measurement.ResetBridgeLower

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.GatePair QuantumLearning.StopBridge.Declared

variable {Ω : Type} [Fintype Ω] {depth : Ω → ℕ} {m k b n : ℕ}
  {L : Set (List ℕ)} {γ : Angle}

/-- `available` is given by `∃ i : Fin m, (after L (i.val+1)).Nonempty`. -/
def available (m : ℕ) (L : Set (List ℕ)) : Prop := ∃ i : Fin m, (after L (i.val+1)).Nonempty

/-- `menu` in the companion construction. -/
def menu (γ : Angle) (h : available m L) : Menu where
  L := m
  γ := fun _ => γ
  permitted := {i | (after L (i.val+1)).Nonempty}
  available := h

lemma permitted (hl : Schedules m L) (hi : (after L n).Nonempty) :
    0 < n ∧ n ≤ m ∧ Schedules (m-n) (after L n) := by
  obtain ⟨l,h⟩ := hi
  refine ⟨hl.positive (n::l) h _ List.mem_cons_self,
    hl.le (l := n::l) h List.mem_cons_self,⟨⟨l,h⟩,?_,?_⟩⟩
  · intro t ht
    have he := hl.total (n::t) ht
    rw [List.sum_cons] at he
    omega
  · exact fun t ht i hi => hl.positive (n::t) ht i (List.mem_cons_of_mem _ hi)

lemma active (hl : Schedules m L) (hm : 0 < m) : available m L := by
  obtain ⟨l,h⟩ := hl.nonempty
  cases l with
  | nil => have := hl.total [] h; simp at this; omega
  | cons i l =>
    have hf : (after L i).Nonempty := ⟨l,h⟩
    obtain ⟨hi,hb,_⟩ := permitted hl hf
    refine ⟨⟨i-1,by omega⟩,?_⟩
    simpa only [Nat.sub_add_cancel hi] using hf

/-- `design` has type `GatePair.Tree` in the companion construction. -/
def design (γ : Angle) (m : ℕ) (L : Set (List ℕ)) : GatePair.Tree := by
  classical
  exact if h : available m L then
    .node (menu γ h) (fun i : Fin m => design γ (m-(i.val+1)) (after L (i.val+1)))
    else .done
termination_by m
decreasing_by
  exact Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) (by omega)

lemma unfold_design (γ : Angle) (ha : available m L) :
    design γ m L = .node (menu γ ha)
      (fun i : Fin m => design γ (m-(i.val+1)) (after L (i.val+1))) := by
  rw [design,dite_eq_left ha]

lemma design_zero (γ : Angle) (L : Set (List ℕ)) : design γ 0 L = .done := by
  have hn : ¬ available 0 L := fun ⟨i,_⟩ => Fin.elim0 i
  rw [design,dite_eq_right hn]

/-- `unitAngle` has type `Angle` in the companion construction. -/
def unitAngle : Angle := ⟨1,by norm_num,by linarith [Real.pi_gt_three]⟩

/-- `F` is given by `(design unitAngle m L).info`. -/
def F (m : ℕ) (L : Set (List ℕ)) := (design unitAngle m L).info

lemma F_zero (L : Set (List ℕ)) : F 0 L = 0 := by rw [F,design_zero,Tree.info]

lemma F_nonneg (m : ℕ) (L : Set (List ℕ)) : 0 ≤ F m L := Tree.info_nonneg _

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
