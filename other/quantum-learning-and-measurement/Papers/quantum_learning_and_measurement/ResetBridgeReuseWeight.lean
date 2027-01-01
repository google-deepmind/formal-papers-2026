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

public import Papers.quantum_learning_and_measurement.ResetBridgeReuseStateBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Comparing the future weight at two calibration lengths
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

open scoped Kronecker
open Precision

variable {α ι Ω : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype Ω]
  {L : Set (List ℕ)} {l : List ℕ} {P : Ω → Mat n → ℝ}


lemma charge_mono (h : b ≤ k) (hb : 0 < b) (m : ℕ) : charge k m ≤ charge b m := by
  have hd : (b:ℝ) ≤ k := Nat.cast_le.mpr h
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hd)) (Nat.cast_nonneg _)

lemma weight_mono (h : b ≤ k) (hb : 0 < b) (l : List ℕ) : weight k l ≤ weight b l :=
  List.sum_le_sum fun i _ => charge_mono h hb i

lemma weight_cons (b i : ℕ) (l : List ℕ) :
    weight b (i :: l) = charge b i + weight b l := rfl

lemma weight_short (hb : 0 < b) (hl : ∀ i ∈ l, i ≤ b) : weight b l = l.sum := by
  rw [Nat.cast_list_sum,weight,Declared.cost]
  exact congrArg List.sum (List.map_congr_left fun i hi => charge_short hb (hl i hi))

lemma member_le (h : m ∈ l) : m ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|hh
    · exact Nat.le_add_right _ _
    exact (ih hh).trans (Nat.le_add_left _ _)

lemma Paths.short (h : Paths k L w) (hb : 0 < b) (hw : w ≤ (b : ℝ)) :
    Paths b L w := by
  intro l hl
  have hs := h.permits hl
  have hu : l.sum ≤ b := Nat.cast_le.mp (hs.trans hw)
  exact ⟨(h _ hl).1,(weight_short hb (fun i hi => (member_le hi).trans hu)).trans_le hs⟩

lemma individual (b m : ℕ) : charge b m = max (m:ℝ) ((m:ℝ)^2/b) := by
  rw [charge,mul_max_of_nonneg _ _ (Nat.cast_nonneg _),mul_one,← mul_div_assoc,sq]

lemma two_costs (b : ℕ) (l : List ℕ) :
    max (l.sum:ℝ) (Declared.cost (fun i : ℕ => (i:ℝ)^2) l / b) ≤ weight b l ∧
    weight b l ≤ 2 * max (l.sum:ℝ) (Declared.cost (fun i : ℕ => (i:ℝ)^2) l / b) := by
  have he : Declared.cost (fun i : ℕ => (i:ℝ)^2) l / b =
      Declared.cost (fun i : ℕ => (i:ℝ)^2/b) l := by
    rw [div_eq_inv_mul,multiply_cost]
    simp only [div_eq_inv_mul]
  rw [he]
  clear he
  constructor
  · exact max_le (weight_ge b l) (List.sum_le_sum fun i _ =>
      (le_max_right (i:ℝ) _).trans_eq (individual b i).symm)
  have hs : weight b l ≤ (l.sum:ℝ) + Declared.cost (fun i : ℕ => (i:ℝ)^2/b) l := by
    induction l with
    | nil => simp [weight,Declared.cost]
    | cons i l ih =>
      have hh : charge b i ≤ (i:ℝ) + (i:ℝ)^2/b := by
        rw [individual]
        exact max_le (le_add_of_nonneg_right (by positivity))
          (le_add_of_nonneg_left (by positivity))
      rw [weight_cons,List.sum_cons,Nat.cast_add]
      rw [show Declared.cost _ (i :: l) =
        (i:ℝ)^2/b + Declared.cost (fun j : ℕ => (j:ℝ)^2/b) l from rfl]
      linarith only [ih,hh]
  exact hs.trans (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))

end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
