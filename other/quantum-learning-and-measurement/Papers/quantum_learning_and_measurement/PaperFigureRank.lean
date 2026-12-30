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

public import Papers.quantum_learning_and_measurement.PaperFigureTotals

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Relating an exact threshold count to an order statistic
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators

/-- `ranked` is given by `l.mergeSort (fun x y => decide (x ≤ y))`. -/
def ranked (l : List ℝ) := l.mergeSort (fun x y => decide (x ≤ y))

lemma ranked_perm (l : List ℝ) : (ranked l).Perm l := List.mergeSort_perm _ _

lemma ranked_mono (l : List ℝ) : (ranked l).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun x y : ℝ => decide (x ≤ y))
    (by simpa using (fun x y z : ℝ => @le_trans ℝ _ x y z))
    (by simpa using (fun x y : ℝ => le_total x y)) l
  simpa only [ranked,decide_eq_true_eq] using h

lemma get_mono {l : List ℝ} (h : l.Pairwise (· ≤ ·)) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) : l[i] ≤ l[j] := by
  rcases hij.eq_or_lt with he | he
  · subst j; exact le_rfl
  exact List.pairwise_iff_getElem.mp h i j hi hj he

lemma rank_test {l : List ℝ} (h : l.Pairwise (· ≤ ·)) {i : ℕ}
    (hi : i < l.length) (m : ℕ) :
    m ≤ testR l[i] ↔ l.length - i ≤ above l m := by
  let p := fun x => decide (m ≤ testR x)
  have hp : Monotone testR := fun _ _ ha =>
    Nat.floor_mono (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 10000))
  have body (k : ℕ) : above l m =
      ((l.take k).filter p).length + ((l.drop k).filter p).length := by
    have h' := congrArg (fun xs : List ℝ => (xs.filter p).length) (List.take_append_drop k l)
    simpa only [above,List.filter_append,List.length_append] using h'.symm
  constructor
  · intro hm
    have hd : (l.drop i).filter p = l.drop i := by
      apply List.filter_eq_self.mpr
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_drop]
      simp only [p,decide_eq_true_eq]
      exact hm.trans (hp (get_mono h hi _ (Nat.le_add_right _ _)))
    rw [body i,hd,List.length_drop]
    exact Nat.le_add_left _ _
  intro ha
  by_contra hm
  have ht : (l.take (i+1)).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take]
    simp only [p,decide_eq_true_eq]
    rw [List.length_take] at hj
    exact fun he => hm (he.trans (hp (get_mono h _ hi (by omega))))
  rw [body (i+1),ht,List.length_nil,zero_add] at ha
  have hu := ha.trans (List.length_filter_le p _)
  rw [List.length_drop] at hu
  omega

lemma rank_fraction (l : List ℝ) (i : ℕ) (hi : i < (ranked l).length)
    {m : ℕ} (hm : m ≠ 0) :
    (m:ℝ)/10000 ≤ (ranked l)[i] ↔ l.length - i ≤ above l m := by
  have hh : above (ranked l) m = above l m := ((ranked_perm l).filter _).length_eq
  have h := rank_test (ranked_mono l) hi m
  rw [(ranked_perm l).length_eq,hh,testR,Nat.le_floor_iff' hm] at h
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<10000),mul_comm]
  exact h

end Phase.MemorySchedule.Timing.Figure

end

end Papers.quantum_learning_and_measurement
