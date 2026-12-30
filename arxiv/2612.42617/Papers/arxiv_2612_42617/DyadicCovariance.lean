/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.WhitenedCovariance
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Dyadic blocks for a finite covariance spectrum

The positive entries of `d` are partitioned into half-open intervals with
upper endpoints `b/2^j`. The finite level count uses the smallest occupied
eigenvalues and allows any number of intervening empty blocks.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

/-- Upper endpoint for the level with integer index `j`. -/
noncomputable def dyadicUpper (b : ℝ) (j : ℕ) : ℝ := b / 2^j

theorem exists_dyadicLevel {b x : ℝ} (hx : 0 < x) (hxb : x ≤ b) :
    ∃ j : ℕ, dyadicUpper b (j+1) < x ∧ x ≤ dyadicUpper b j := by
  obtain ⟨j, h₁, h₂⟩ := exists_nat_pow_near ((one_le_div hx).mpr hxb) (by norm_num : (1 : ℝ) < 2)
  refine ⟨j, (div_lt_iff₀ (by positivity)).mpr ?_, (le_div_iff₀ (by positivity)).mpr ?_⟩
  · simpa only [mul_comm] using (div_lt_iff₀ hx).mp h₂
  · simpa only [mul_comm] using (le_div_iff₀ hx).mp h₁

/-- Each positive entry below `b` is assigned its dyadic level. The default value
for entries outside `(0,b]` never contributes to a positive spectrum block. -/
noncomputable def dyadicLevel (b x : ℝ) : ℕ :=
  if h : 0 < x ∧ x ≤ b then (exists_dyadicLevel h.1 h.2).choose else 0

theorem dyadicLevel_spec {b x : ℝ} (hx : 0 < x) (hxb : x ≤ b) :
    dyadicUpper b (dyadicLevel b x + 1) < x ∧ x ≤ dyadicUpper b (dyadicLevel b x) := by
  simp only [dyadicLevel, dite_eq_left (And.intro hx hxb)]
  exact (exists_dyadicLevel hx hxb).choose_spec

/-- Positive coordinates of a finite spectrum. -/
noncomputable def positiveCoordinates (d : Fin p → ℝ) : Finset (Fin p) :=
    univ.filter fun i => 0 < d i

/-- All indices `0,…,k−1` suffice, with `k = 0` for the zero spectrum. -/
noncomputable def dyadicLevelCount (b : ℝ) (d : Fin p → ℝ) : ℕ :=
  (positiveCoordinates d).sup fun i => dyadicLevel b (d i) + 1

/-- The positive coordinates assigned to level `j`. -/
noncomputable def dyadicBlock (b : ℝ) (d : Fin p → ℝ) (j : ℕ) : Finset (Fin p) :=
  (positiveCoordinates d).filter fun i => dyadicLevel b (d i) = j

@[simp] theorem mem_dyadicBlock {b : ℝ} {d : Fin p → ℝ} {i : Fin p} {j : ℕ} :
    i ∈ dyadicBlock b d j ↔ 0 < d i ∧ dyadicLevel b (d i) =
      j := by simp [dyadicBlock, positiveCoordinates]

theorem dyadicLevel_lt_count {b : ℝ} {d : Fin p → ℝ} {i : Fin p} (hi : 0 < d i) :
    dyadicLevel b (d i) < dyadicLevelCount b d :=
  Nat.succ_le_iff.mp (Finset.le_sup (f := fun i => dyadicLevel b (d i) + 1)
    (show i ∈ positiveCoordinates d by simpa [positiveCoordinates] using hi))

theorem dyadicBlock_disjoint {b : ℝ} {d : Fin p → ℝ} {j k : ℕ} (h : j ≠ k) :
    Disjoint (dyadicBlock b d j) (dyadicBlock b d k) :=
  Finset.disjoint_left.mpr fun _ hj hk =>
    h ((mem_dyadicBlock.mp hj).2.symm.trans (mem_dyadicBlock.mp hk).2)

theorem mem_dyadicBlock_unique {b : ℝ} {d : Fin p → ℝ} {i : Fin p} (hi : 0 < d i) :
    ∃! j : Fin (dyadicLevelCount b d), i ∈ dyadicBlock b d j := by
  refine ⟨⟨dyadicLevel b (d i), dyadicLevel_lt_count hi⟩, mem_dyadicBlock.mpr ⟨hi, rfl⟩, ?_⟩
  exact fun j hj => Fin.ext (mem_dyadicBlock.mp hj).2.symm

theorem dyadicBlock_bounds {b : ℝ} {d : Fin p → ℝ} (hdb : ∀ i, d i ≤ b) {i : Fin p} {j : ℕ}
    (hi : i ∈ dyadicBlock b d j) : dyadicUpper b j / 2 < d i ∧ d i ≤ dyadicUpper b j := by
  obtain ⟨hpos, rfl⟩ := mem_dyadicBlock.mp hi
  simpa only [dyadicUpper, pow_succ, div_mul_eq_div_div] using dyadicLevel_spec hpos (hdb i)

private theorem dyadicUpper_eq_mul_geometric (b : ℝ) (j : ℕ) :
    dyadicUpper b j = b * (1/2 : ℝ)^j := by
  simp [dyadicUpper, div_eq_mul_inv]

/-- The total upper-endpoint budget holds for any truncation of the blocks. -/
theorem sum_dyadicUpper_le (k : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ∑ j : Fin k, dyadicUpper b j ≤ 2*b := by
  rw [Fin.sum_univ_eq_sum_range, ← mul_comm b 2]
  simp only [dyadicUpper_eq_mul_geometric, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_geometric_two_le k) hb

/-- The level-dependent probability cost is summable. In particular `a=1` costs
`4b` and the union-bound offset `a=4` costs `10b`. -/
theorem sum_weighted_dyadicUpper_le (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ j : Fin k, ((j : ℝ) + a) * dyadicUpper b j ≤ (2 + 2*a)*b := by
  have h₀ := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
  have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1/2 : ℝ)) (by norm_num)
  have hw : HasSum (fun j : ℕ => ((j : ℝ) + a) * (1/2 : ℝ)^j) (2 + 2*a) := by
    convert h₁.add (h₀.mul_left a) using 1
    · funext j; ring
    · ring
  have hle := hw.summable.sum_le_tsum (range k) (fun j _ => by positivity)
  rw [hw.tsum_eq] at hle
  calc ∑ j : Fin k, ((j : ℝ)+a) * dyadicUpper b j = (∑ j ∈ range k, ((j:ℝ)+a) * (1/2:ℝ)^j)*b := by
         rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
         apply Finset.sum_congr rfl; intro j _; rw [dyadicUpper_eq_mul_geometric]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hle hb

/-- The dyadic ceiling overcounts each positive eigenvalue by at most two, so the
sum of ceiling times block dimension costs at most twice the trace. -/
theorem sum_dyadicUpper_mul_card_le {b : ℝ} {d : Fin p → ℝ} (hd : ∀
    i, 0 ≤ d i) (hdb : ∀ i, d i ≤ b) :
    ∑ j : Fin (dyadicLevelCount b d), dyadicUpper b j *
      (dyadicBlock b d j).card ≤ 2 * ∑ i, d i := by
  let k := dyadicLevelCount b d
  have hmap : ∀ i ∈ positiveCoordinates d, dyadicLevel b (d i) ∈ range k := by
    intro i hi
    exact mem_range.mpr (dyadicLevel_lt_count (by simpa [positiveCoordinates] using hi))
  have hsum := Finset.sum_fiberwise_of_maps_to hmap (fun i => 2*d i)
  change (∑ j ∈ range k, ∑ i ∈ dyadicBlock b d j, 2*d i) = _ at hsum
  calc ∑ j : Fin k, dyadicUpper b j * (dyadicBlock b d j).card =
         ∑ j ∈ range k, ∑ _i ∈ dyadicBlock b d j, dyadicUpper b j := by
           rw [← Fin.sum_univ_eq_sum_range]; simp [mul_comm]
       _ ≤ ∑ j ∈ range k, ∑ i ∈ dyadicBlock b d j, 2*d i := by
         apply Finset.sum_le_sum; intro j _; apply Finset.sum_le_sum; intro i hi
         linarith [(dyadicBlock_bounds hdb hi).1]
       _ = ∑ i ∈ positiveCoordinates d, 2*d i := hsum
       _ = 2 * ∑ i, d i := by
         rw [Finset.mul_sum, positiveCoordinates, Finset.sum_filter]; apply Finset.sum_congr rfl
         intro i _; by_cases h : 0 < d i
         · simp [h]
         · simp [le_antisymm (le_of_not_gt h) (hd i)]

/-- The diagonal operator norm supplies the upper endpoint without a spectral gap assumption. -/
theorem diagonal_entry_le_opNorm (d : Fin p → ℝ) (i : Fin p) : d i ≤ ‖diagonal d‖ := by
  rw [l2_opNorm_diagonal]
  exact (le_abs_self _).trans (norm_le_pi_norm d i)

end Papers.arxiv_2612_42617
