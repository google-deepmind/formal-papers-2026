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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A weighted product inequality

Two entries of total mass at most one can be replaced by their weighted
mean. The difference is a sum of two weighted squares. Induction proves
the product estimate, including zero masses and signed observations.
-/

open Finset
noncomputable section
namespace QuantumLearning.GuardedPhase

/-- Weighted sum of one and the square of the observation. -/
def factor (p x : ℝ) : ℝ := 1 - p + p * x^2

variable {a b x y : ℝ}

theorem factor_nonneg (ha : 0 ≤ a) (ha' : a ≤ 1) (x : ℝ) :
    0 ≤ factor a x := add_nonneg (sub_nonneg.mpr ha') (mul_nonneg ha (sq_nonneg _))

/-- The exact gap in a two-entry compression. -/
theorem merge_gap (hr : 0 < a + b) (x y : ℝ) :
    factor a x * factor b y - factor (a+b) ((a*x+b*y)/(a+b)) =
      a*b*((1-x*y)^2 + (1-(a+b))/(a+b)*(x-y)^2) := by
  unfold factor
  field_simp
  ring

theorem merge_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : a + b ≤ 1) (x y : ℝ) :
    factor (a+b) ((a*x+b*y)/(a+b)) ≤ factor a x * factor b y := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simp [factor, ha', hb']
  · rw [← sub_nonneg, merge_gap h]
    have := sub_nonneg.mpr hr
    positivity

/-- At total mass one only the first square must vanish. -/
theorem merge_eq (ha : 0 < a) (hb : 0 < b) (hr : a + b ≤ 1)
    (h : factor (a + b) ((a * x + b * y) / (a + b)) = factor a x * factor b y) :
    x*y = 1 ∧ (a+b < 1 → x = y) := by
  have ht := add_pos ha hb
  have hz := merge_gap ht x y
  rw [h, sub_self] at hz
  have he := (mul_eq_zero.mp hz.symm).resolve_left (mul_pos ha hb).ne'
  have hn : 0 ≤ (1-(a+b))/(a+b)*(x-y)^2 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hr) ht.le) (sq_nonneg _)
  have hxy : (1-x*y)^2 = 0 := by linarith only [he,hn,sq_nonneg (1-x*y)]
  refine ⟨(sub_eq_zero.mp (sq_eq_zero_iff.mp hxy)).symm, fun hr' => ?_⟩
  rw [hxy, zero_add] at he
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left
    (div_pos (sub_pos.mpr hr') ht).ne'))

variable {ι : Type*} {p X : ι → ℝ} {s : Finset ι}

/-- Weighted average over the given set, with value zero for zero total mass. -/
def mean (s : Finset ι) (p X : ι → ℝ) :=
  (∑ i ∈ s, p i * X i) / (∑ i ∈ s, p i)

theorem mul_mean (hp : ∀ i, 0 ≤ p i) (s : Finset ι) (X : ι → ℝ) :
    (∑ i ∈ s, p i) * mean s p X = ∑ i ∈ s, p i * X i := by
  unfold mean
  by_cases h : ∑ i ∈ s, p i = 0
  · rw [h, zero_mul]
    exact (sum_eq_zero fun i hi => mul_eq_zero_of_left
      (le_antisymm ((single_le_sum (fun j _ => hp j) hi).trans_eq h) (hp i)) _).symm
  · exact mul_div_cancel₀ _ h

theorem mean_insert [DecidableEq ι] {i : ι} (hi : i ∉ s)
    (hp : ∀ j, 0 ≤ p j) (X : ι → ℝ) :
    mean (insert i s) p X =
      (p i * X i + (∑ j ∈ s, p j) * mean s p X) / (p i + ∑ j ∈ s, p j) := by
  rw [mul_mean hp, mean, sum_insert hi, sum_insert hi]

theorem compress (hp : ∀ i, 0 ≤ p i) (hm : ∑ i ∈ s, p i ≤ 1) (X : ι → ℝ) :
    factor (∑ i ∈ s, p i) (mean s p X) ≤ ∏ i ∈ s, factor (p i) (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [factor]
  | @insert i s hi ih =>
    rw [sum_insert hi] at hm
    rw [sum_insert hi, prod_insert hi, mean_insert hi hp]
    have hs : 0 ≤ ∑ j ∈ s, p j := sum_nonneg fun j _ => hp j
    exact (merge_le (hp i) hs hm _ _).trans (mul_le_mul_of_nonneg_left
      (ih (by linarith only [hm,hp i])) (factor_nonneg (hp i) (by linarith only [hm,hs]) _))

/-- The square of a weighted mean is controlled by one quadratic
factor per entry. The observations can be arbitrary real numbers. -/
theorem weighted_product [Fintype ι] (hp : ∀ i, 0 ≤ p i)
    (hm : ∑ i, p i = 1) (X : ι → ℝ) :
    (∑ i, p i * X i)^2 ≤ ∏ i, (1 - p i + p i * (X i)^2) := by
  simpa only [mean, factor, hm, div_one, sub_self, zero_add, one_mul] using
    compress hp hm.le X

/-- With at least two entries and positive weights, equality forces
equality both at the last merge and on the remaining entries. -/
theorem compress_eq_erase [DecidableEq ι] (hp : ∀ i, 0 < p i)
    (hm : ∑ i ∈ s, p i ≤ 1) (hn : 2 ≤ s.card) {i : ι} (hi : i ∈ s)
    (he : factor (∑ j ∈ s, p j) (mean s p X) = ∏ j ∈ s, factor (p j) (X j)) :
    X i * mean (s.erase i) p X = 1 ∧
      ((∑ j ∈ s, p j) < 1 → X i = mean (s.erase i) p X) ∧
      factor (∑ j ∈ s.erase i, p j) (mean (s.erase i) p X) =
        ∏ j ∈ s.erase i, factor (p j) (X j) := by
  have hne : (s.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi]; omega)
  have hpos : 0 < ∑ j ∈ s.erase i, p j := sum_pos (fun j _ => hp j) hne
  have hm' := (add_sum_erase s p hi).trans_le hm
  have hi' : p i < 1 := by linarith only [hm',hpos]
  have hf : 0 < factor (p i) (X i) :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hi') (mul_nonneg (hp i).le (sq_nonneg _))
  have h0 (j : ι) := (hp j).le
  have hrest := compress h0 (s := s.erase i) (by linarith only [hm',hp i]) X
  have hlo := merge_le (hp i).le hpos.le hm' (X i) (mean (s.erase i) p X)
  have hhi := mul_le_mul_of_nonneg_left hrest hf.le
  rw [← insert_erase hi, sum_insert (notMem_erase i s), prod_insert (notMem_erase i s),
    mean_insert (notMem_erase i s) h0] at he
  obtain ⟨hxy,hx⟩ := merge_eq (hp i) hpos hm' (le_antisymm hlo (hhi.trans_eq he.symm))
  exact ⟨hxy, fun hl => hx ((add_sum_erase s p hi).trans_lt hl),
    mul_left_cancel₀ hf.ne' (le_antisymm hhi (he.symm.trans_le hlo))⟩

theorem compress_eq_of_lt (hp : ∀ i, 0 < p i) (hx : ∀ i, 0 ≤ X i)
    (hm : ∑ i ∈ s, p i < 1) (hn : 2 ≤ s.card)
    (he : factor (∑ i ∈ s, p i) (mean s p X) = ∏ i ∈ s, factor (p i) (X i)) :
    ∀ i ∈ s, X i = 1 := by
  classical
  intro i hi
  obtain ⟨hxy,hx',_⟩ := compress_eq_erase hp hm.le hn hi he
  rw [← hx' hm] at hxy
  nlinarith only [hx i,hxy]

/-- For three or more entries with positive weights, equality in the
weighted product estimate is rigid on nonnegative observations. -/
theorem weighted_product_eq [Fintype ι] (hp : ∀ i, 0 < p i)
    (hx : ∀ i, 0 ≤ X i) (hm : ∑ i, p i = 1) (hn : 3 ≤ Fintype.card ι)
    (he : (∑ i, p i * X i) ^ 2 = ∏ i, (1 - p i + p i * (X i) ^ 2)) :
    ∀ i, X i = 1 := by
  classical
  intro i
  have he' : factor (∑ j, p j) (mean univ p X) = ∏ j, factor (p j) (X j) := by
    simpa only [mean, factor, hm, div_one, sub_self, zero_add, one_mul] using he
  have hn' : 2 ≤ (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
    omega
  have hmass := (add_sum_erase univ p (mem_univ i)).trans hm
  have hlt : ∑ j ∈ univ.erase i, p j < 1 := by linarith only [hmass,hp i]
  obtain ⟨hxy,_,hrest⟩ := compress_eq_erase hp hm.le
    (by rw [card_univ]; omega) (mem_univ i) he'
  have hu := compress_eq_of_lt hp hx hlt hn' hrest
  have hpos : 0 < ∑ j ∈ univ.erase i, p j :=
    sum_pos (fun j _ => hp j) (card_pos.mp (by omega))
  have hm' : mean (univ.erase i) p X = 1 := by
    unfold mean
    rw [div_eq_one_iff_eq hpos.ne']
    exact sum_congr rfl fun j hj => by rw [hu j hj,mul_one]
  rwa [hm',mul_one] at hxy

end QuantumLearning.GuardedPhase

end

end Papers.quantum_learning_and_measurement
