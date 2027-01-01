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

public import Papers.quantum_learning_and_measurement.StopBridgeChoices

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}

variable {D : Finset ℕ} {q : ℕ → ℝ}

lemma Weights.reach_nonneg (h : Weights D q) (j : ℕ) : 0 ≤ reach D q j := by
  refine sum_nonneg fun i hi => ?_
  split
  · exact h.nonneg i hi
  exact le_rfl

lemma Weights.reach_le (h : Weights D q) (j : ℕ) : reach D q j ≤ 1 := by
  rw [← h.mass]
  refine sum_le_sum fun i hi => ?_
  split
  · exact le_rfl
  exact h.nonneg i hi

lemma Weights.positive (h : Weights D q) : ∃ i ∈ D, 0 < q i := by
  by_contra! e
  have hh := sum_nonpos e
  rw [h.mass] at hh
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hh

lemma Weights.average (h : Weights D q) (r : ℝ) : ∑ i ∈ D, q i * r = r := by
  rw [← Finset.sum_mul,h.mass,one_mul]

namespace Choices

variable {d : Choices} {p : ℕ → ℝ}

lemma align (h : ∀ i : Fin d.count, p i = q (d.atIndex i)) (f : ℕ → ℝ → ℝ) :
    (∑ j ∈ range d.count, f (d.grid.b (j+1)) (p j)) = ∑ i ∈ d.set, f i (q i) := by
  rw [← Fin.sum_univ_eq_sum_range,← d.sum_eq]
  simp only [endpoint,point_at,h]

lemma group (h : ∀ i : Fin d.count, p i = q (d.atIndex i)) (j : ℕ) :
    callTail d.grid p j = reach d.set q j :=
  align h (fun i r => if j < i then r else 0)

/-- `block` is given by `Repeat.block d.grid d.pos`. -/
def block (d : Choices) := Repeat.block d.grid d.pos

lemma group_response (h : ∀ i : Fin d.count, p i = q (d.atIndex i)) (hl : d.last ≤ L) :
    response d.count (d.block.total 1) p ^ 2 = reward L d.set q := by
  change response d.count (cumulative d.grid (d.block.speed 1)) p ^ 2 = _
  rw [grouped_response, reward_extend (fun _ hi => d.le_last hi) q hl]
  change (∑ j ∈ range (d.grid.b d.count), d.block.speed 1 j * √(callTail d.grid p j)) ^ 2 = _
  simp only [grid_last,group h,reward,spanSum]
  have hs (j) : d.block.speed 1 j = 1 := (Repeat.width 1).trans (abs_of_nonneg zero_le_one)
  simp only [hs,one_mul]

lemma evaluation (h : ∀ i : Fin d.count, p i = q (d.atIndex i)) (hl : d.last ≤ L)
    (C : ℕ → Layout ℝ) :
    (response d.count (d.block.total 1) p)^2 +
      (∑ i : Fin d.count, p i * (C (d.atIndex i)).value 1) =
      reward L d.set q + ∑ i ∈ d.set, q i * (C i).value 1 := by
  rw [group_response h hl,← d.sum_eq]
  simp only [h]

lemma block_cost (d : Choices) (hq : Weights d.set q) {a : ℝ} (ha : 0 ≤ a)
    (hl : d.last ≤ L) :
    reward L d.set q ≤ shifted L a * ∑ i ∈ d.set, q i * ((i:ℝ)^2 + a*i) := by
  have h (i : Fin d.count) : d.load q i = q (d.atIndex i) := by rw [load,point_at]
  rw [← group_response h hl]
  change response d.count ((Repeat.block d.grid d.pos).total 1) _ ^ 2 ≤ _
  rw [Repeat.response]
  have hb := d.grid.cap_bound (d.load_law hq) ha (L:=L) (by rw [grid_last]; exact hl)
  refine hb.trans_eq ?_
  rw [Grid.second,Grid.mean,align h (fun i r => (i:ℝ)^2 * r),align h (fun i r => (i:ℝ)*r),
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact congrArg (shifted L a * ·) (sum_congr rfl fun _ _ => by ring)

end Choices

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
