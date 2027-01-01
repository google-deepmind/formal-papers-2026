/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Papers.other_five_squarings.Paper46Simplex
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Papers.other_five_squarings

@[expose] public section

/-!
# Certified contact weights

Bounds on the contact weights on the entire degree-33 witness cube.
The products are tested by seventeen cross-multiplied integer inequalities.
-/

namespace Paper46Weights

open Finset Polynomial Paper46Rows Paper46Simplex Paper46Bridge Paper46Scalar

/-- Lower numerator for the ith contact abscissa, with the final abscissa fixed at one. -/
def lower (i : Fin 17) : ℤ :=
  if hi : i.val < 16 then (cube scaledCenter radiusNum (node ⟨i.val, hi⟩)).lo else D

/-- Upper numerator for the ith contact abscissa, with the final abscissa fixed at one. -/
def upper (i : Fin 17) : ℤ :=
  if hi : i.val < 16 then (cube scaledCenter radiusNum (node ⟨i.val, hi⟩)).hi else D

theorem lower_pos (i : Fin 17) : 0 < lower i := by
  fin_cases i <;> decide +kernel

theorem lower_le_upper (i : Fin 17) : lower i ≤ upper i := by
  fin_cases i <;> decide +kernel

private theorem next_interval (i : Fin 16) : upper i.castSucc < lower i.succ := by
  fin_cases i <;> decide +kernel

theorem separated {i j : Fin 17} (h : i < j) : upper i < lower j := by
  have hm : StrictMono lower :=
    (Fin.strictMono_iff_lt_succ (n := 16)).mpr fun k =>
      (lower_le_upper k.castSucc).trans_lt (next_interval k)
  let k : Fin 16 := ⟨i.val, by omega⟩
  have hk : k.succ ≤ j := h
  exact (next_interval k).trans_le (hm.monotone hk)

/-- Lower bound for D² times the absolute difference of two squared contacts. -/
def delta (i j : Fin 17) : ℤ :=
  if j < i then lower i ^ 2 - upper j ^ 2 else lower j ^ 2 - upper i ^ 2

theorem delta_pos {i j : Fin 17} (h : j ≠ i) : 0 < delta i j := by
  have hf {k l : Fin 17} (hkl : k < l) : upper k ^ 2 < lower l ^ 2 :=
    (sq_lt_sq₀ ((lower_pos k).le.trans (lower_le_upper k)) (lower_pos l).le).mpr
      (separated hkl)
  unfold delta
  split
  · exact sub_pos.mpr (hf (by assumption))
  · exact sub_pos.mpr (hf (by omega))

private def accumulate (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => accumulate f n * f n

private theorem accumulate_eq (f : ℕ → ℤ) (n : ℕ) :
    accumulate f n = ∏ j : Fin n, f j.val := by
  induction n with
  | zero => rw [accumulate, Fin.prod_univ_zero]
  | succ n ih =>
    rw [accumulate, ih]
    exact (Fin.prod_univ_castSucc (fun j : Fin (n + 1) => f j.val)).symm

private def exceptProd (i : Fin 17) (f : Fin 17 → ℤ) : ℤ :=
  accumulate (fun j => if Fin.ofNat 17 j = i then 1 else f (Fin.ofNat 17 j)) 17

private theorem exceptProd_eq (i : Fin 17) (f : Fin 17 → ℤ) :
    exceptProd i f = ∏ j ∈ univ.erase i, f j := by
  rw [exceptProd, accumulate_eq]
  simp only [Fin.ofNat_val_eq_self]
  rw [← prod_erase_mul univ (fun j => if j = i then 1 else f j) (mem_univ i),
    ite_eq_left rfl, mul_one]
  exact prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1

private def row (i : Fin 17) : Prop :=
  100001 * (D * exceptProd i (fun j => upper j ^ 2)) ≤
    (100 * (q i : ℤ)) * (lower i * exceptProd i (delta i))

private theorem row_true (i : Fin 17) : row i := by
  unfold row
  fin_cases i <;> decide +kernel

theorem integer_bound (i : Fin 17) :
    100001 * (D * ∏ j ∈ univ.erase i, upper j ^ 2) ≤
      (100 * (q i : ℤ)) * (lower i * ∏ j ∈ univ.erase i, delta i j) := by
  simpa only [row, exceptProd_eq] using row_true i

noncomputable section

theorem contact_bounds {z : Fin 33 → ℝ}
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100))
    (i : Fin 17) :
    (lower i : ℝ) ≤ D * contact z i ∧ (D : ℝ) * contact z i ≤ upper i := by
  rw [← radius_eq] at hz
  unfold lower upper contact
  by_cases hi : i.val < 16
  · simp only [dite_eq_left hi]
    exact cube_mem D_pos radiusNum_nonneg scaledCenter hz (node ⟨i.val, hi⟩)
  · simp only [dite_eq_right hi, mul_one, le_refl, and_self]

private theorem sq_bounds {z : Fin 33 → ℝ}
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100))
    (i : Fin 17) :
    (lower i : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 * nodes (contact z) i ∧
      (D : ℝ) ^ 2 * nodes (contact z) i ≤ (upper i : ℝ) ^ 2 := by
  obtain ⟨ha, hb⟩ := contact_bounds hz i
  have hp : (0 : ℝ) ≤ lower i := by exact_mod_cast (lower_pos i).le
  rw [nodes, ← mul_pow]
  exact ⟨pow_le_pow_left₀ hp ha 2, pow_le_pow_left₀ (hp.trans ha) hb 2⟩

private theorem gap_bound {z : Fin 33 → ℝ}
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100))
    (i j : Fin 17) :
    (delta i j : ℝ) ≤ (D : ℝ) ^ 2 * |nodes (contact z) i - nodes (contact z) j| := by
  unfold delta
  split
  · rw [Int.cast_sub, Int.cast_pow, Int.cast_pow]
    refine le_trans (sub_le_sub (sq_bounds hz i).1 (sq_bounds hz j).2) ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
  · rw [Int.cast_sub, Int.cast_pow, Int.cast_pow]
    refine le_trans (sub_le_sub (sq_bounds hz j).1 (sq_bounds hz i).2) ?_
    rw [← mul_sub, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)

private theorem basis_bound {z : Fin 33 → ℝ}
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100))
    {i j : Fin 17} (hji : j ≠ i) :
    |(Lagrange.basisDivisor (nodes (contact z) i) (nodes (contact z) j)).eval 0| *
      (delta i j : ℝ) ≤ (upper j : ℝ) ^ 2 := by
  obtain ⟨hm, hx⟩ := contact_geometry z hz
  have hne : nodes (contact z) i ≠ nodes (contact z) j :=
    fun he => hji.symm ((nodes_mono hm (fun k => (hx k).1)).injective he)
  have hn := (abs_pos.mpr (sub_ne_zero.mpr hne)).ne'
  have hy : 0 ≤ nodes (contact z) j := sq_nonneg _
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, zero_sub]
  refine le_trans (mul_le_mul_of_nonneg_left (gap_bound hz i j) (abs_nonneg _)) ?_
  refine le_trans (le_of_eq ?_) (sq_bounds hz j).2
  rw [abs_mul, abs_inv, abs_neg, abs_of_nonneg hy]
  calc
    _ = (D : ℝ) ^ 2 * nodes (contact z) j *
        (|nodes (contact z) i - nodes (contact z) j|⁻¹ *
         |nodes (contact z) i - nodes (contact z) j|) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hn, mul_one]

private theorem product_bound {z : Fin 33 → ℝ}
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100))
    (i : Fin 17) :
    |weight (contact z) i| * (∏ j ∈ univ.erase i, (delta i j : ℝ)) ≤
      ∏ j ∈ univ.erase i, (upper j : ℝ) ^ 2 := by
  rw [weight, Lagrange.basis, eval_prod, Finset.abs_prod, ← Finset.prod_mul_distrib]
  refine prod_le_prod₀ (fun j hj => mul_nonneg (abs_nonneg _) ?_)
    (fun j hj => basis_bound hz (mem_erase.mp hj).1)
  exact_mod_cast (delta_pos (mem_erase.mp hj).1).le

private theorem cancel_bound {x v s p u l m : ℝ}
    (hx : 0 < x) (hs : 0 < s) (hp : 0 < p) (hm : 0 ≤ m)
    (hl : l ≤ s * x) (hv : v * p ≤ u) (ht : 100001 * (s * u) ≤ m * (l * p)) :
    v / x ≤ m / 100001 := by
  rw [div_le_div_iff₀ hx (by norm_num : (0 : ℝ) < 100001)]
  apply le_of_mul_le_mul_right _ (mul_pos hs hp)
  calc
    _ = 100001 * (s * (v * p)) := by ring
    _ ≤ 100001 * (s * u) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hv hs.le) (by norm_num)
    _ ≤ m * (l * p) := ht
    _ ≤ m * (s * x * p) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hl hp.le) hm
    _ = _ := by ring

/-- All seventeen interpolation weight bounds hold throughout the cube.
The extra factor 100001/100000 will give a strict lower bound on the infimum. -/
theorem contact_weight_bound {z : Fin 33 → ℝ}
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100))
    (i : Fin 17) :
    |weight (contact z) i| / contact z i ≤ 100 * (q i : ℝ) / 100001 := by
  have hp : 0 < ∏ j ∈ univ.erase i, (delta i j : ℝ) :=
    prod_pos fun j hj => by exact_mod_cast delta_pos (mem_erase.mp hj).1
  have hd : (0 : ℝ) < D := by exact_mod_cast D_pos
  refine cancel_bound ((contact_geometry z hz).2 i).1 hd hp
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (contact_bounds hz i).1 (product_bound hz i) ?_
  exact_mod_cast integer_bound i

/-- Every polynomial approximating the target at the contacts to this
slightly enlarged tolerance lies in the same translated simplex. -/
theorem enlarged_simplex {z : Fin 33 → ℝ}
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100))
    {h g : ℝ[X]} (hh : h.natDegree ≤ 16) (hg : g.natDegree ≤ 16)
    (hclose : ∀ i, |(oddPoly g).eval (contact z i) - (oddPoly h).eval (contact z i)| ≤
      100001 / 8000000) :
    ∃ a : Fin 18 → ℝ, (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = 1 ∧
      blend (uniformVertices (contact z) h) a = g := by
  obtain ⟨hm, hx⟩ := contact_geometry z hz
  have hr (i : Fin 17) : |error (contact z) h g i| ≤ radius i := by
    rw [abs_error _ _ _ i (hx i).1]
    refine (mul_le_mul (hclose i) (contact_weight_bound hz i)
      (div_nonneg (abs_nonneg _) (hx i).1.le)
      (by norm_num : (0 : ℝ) ≤ 100001 / 8000000)).trans ?_
    rw [radius]
    exact le_of_eq (by ring)
  refine translated_coordinates hm (fun i => (hx i).1) hh hg edge radius edge_pos ?_ ?_
  · intro i
    exact neg_le_iff_add_nonneg.mp (abs_le.mp (hr i)).1
  · have hb : ∑ i, 2 * radius i / edge i ≤ 1 := by rw [mass_exact]; norm_num
    refine le_trans (sum_le_sum fun i _ => ?_) hb
    exact div_le_div_of_nonneg_right
      (by rw [two_mul]; exact add_le_add (abs_le.mp (hr i)).2 le_rfl) (edge_pos i).le

end
end Paper46Weights

end

end Papers.other_five_squarings
