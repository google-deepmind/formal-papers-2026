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

public import Papers.arxiv_2612_42617.MeasurementStatements
import Mathlib.InformationTheory.Hamming

/-!
# A finite spherical packing on a prescribed coordinate support

The normalized signs of a binary code at Hamming distance at least one eighth
of the dimension give squared Euclidean separation at least one half.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2612_42617

variable {ι : Type*} [Fintype ι]

private theorem sum_hamming_weight [DecidableEq ι] (x : ι → Bool) :
    ∑ y : ι → Bool, (1 / 2 : ℝ) ^ hammingDist x y = (3 / 2 : ℝ) ^ Fintype.card ι := by
  classical
  have hprod (y : ι → Bool) : (1 / 2 : ℝ) ^ hammingDist x y =
      ∏ i, if x i ≠ y i then (1 / 2 : ℝ) else 1 := by
    rw [← Finset.prod_filter]
    simp [hammingDist]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) => if x i ≠ b then (1 / 2 : ℝ) else 1)]
  have hcoord (i : ι) : (∑ b : Bool, if x i ≠ b then (1 / 2 : ℝ) else 1) = 3 / 2 := by
    rw [Fintype.sum_bool]
    cases x i <;> norm_num
  simp only [hcoord, prod_const, card_univ]

/-- Maximality guarantees that the open Hamming balls cover every binary word. -/
private theorem exists_covering_code (hm : 0 < Fintype.card ι) :
    ∃ C : Finset (ι → Bool),
      (C : Set (ι → Bool)).Pairwise (fun x y => Fintype.card ι ≤ 8 * hammingDist x y) ∧
      ∀ y, ∃ x ∈ C, 8 * hammingDist x y < Fintype.card ι := by
  classical
  let good (C : Finset (ι → Bool)) :=
    (C : Set (ι → Bool)).Pairwise (fun x y => Fintype.card ι ≤ 8 * hammingDist x y)
  let codes := univ.filter good
  have hmem (C : Finset (ι → Bool)) : C ∈ codes ↔ good C := by simp [codes]
  obtain ⟨C, hC, hmax⟩ := codes.exists_max_image Finset.card
    ⟨∅, (hmem _).2 (by simp [good])⟩
  have hsep := (hmem _).1 hC
  refine ⟨C, hsep, fun y => ?_⟩
  by_contra! hfar
  have hy : y ∉ C := fun hy => by have := hfar y hy; simp at this; omega
  have hins : good (insert y C) := by
    change (↑(insert y C) : Set (ι → Bool)).Pairwise _
    rw [coe_insert]
    exact hsep.insert fun x hx _ => ⟨by rw [hammingDist_comm]; exact hfar x hx, hfar x hx⟩
  have hcard := hmax _ ((hmem _).2 hins)
  simp [hy] at hcard

/-- Double count the weighted balls, then use (3/2)^8 ≤ 2^5. -/
private theorem log_card_covering_code (C : Finset (ι → Bool))
    (hcover : ∀ y, ∃ x ∈ C, 8 * hammingDist x y < Fintype.card ι) :
    (Fintype.card ι : ℝ) * Real.log 2 / 4 ≤ Real.log (C.card : ℝ) := by
  classical
  let m := Fintype.card ι
  let r := m / 8
  have hone (y : ι → Bool) : 1 ≤ ∑ x ∈ C, (2 : ℝ)^r * (1 / 2 : ℝ)^hammingDist x y := by
    obtain ⟨x, hx, hd⟩ := hcover y
    have hr : hammingDist x y ≤ r := by dsimp [r, m]; omega
    have hpow : (2 : ℝ)^(hammingDist x y) ≤ 2^r := pow_le_pow_right₀ (by norm_num) hr
    calc
      1 ≤ (2 : ℝ)^r * (1 / 2 : ℝ)^hammingDist x y := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
        exact hpow
      _ ≤ _ := Finset.single_le_sum (f := fun x => (2 : ℝ)^r * (1 / 2 : ℝ)^hammingDist x y)
        (fun _ _ => by positivity) hx
  have hnum : (2 : ℝ)^m ≤ C.card * (2^r * (3 / 2 : ℝ)^m) := by
    calc
      (2 : ℝ)^m = ∑ _y : ι → Bool, (1 : ℝ) := by simp [m]
      _ ≤ _ := Finset.sum_le_sum (fun y _ => hone y)
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, sum_hamming_weight]
        simp [m, mul_left_comm]
  obtain ⟨_, hx, _⟩ := hcover (fun _ => false)
  have hc : 0 < (C.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_, hx⟩
  have hlog := Real.log_le_log (by positivity) hnum
  rw [Real.log_mul (ne_of_gt hc) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hratio := Real.log_le_log (by norm_num : (0 : ℝ) < (3 / 2 : ℝ)^8)
    (by norm_num : (3 / 2 : ℝ)^8 ≤ 2^5)
  rw [Real.log_pow, Real.log_pow] at hratio
  norm_num only [Nat.cast_ofNat] at hratio
  have hr : (r : ℝ) * 8 ≤ m := by exact_mod_cast Nat.div_mul_le_self m 8
  have htwo := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  change (m : ℝ) * Real.log 2 / 4 ≤ _
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) htwo,
    mul_nonneg (show (0 : ℝ) ≤ m by positivity) (sub_nonneg.mpr hratio)]

/-- For small dimensions the entire sign cube already has sufficient distance. -/
private theorem exists_binary_code (hm : 2 ≤ Fintype.card ι) :
    ∃ C : Finset (ι → Bool), 4 ≤ C.card ∧
      (Real.log 2 / 8) * (Fintype.card ι : ℝ) ≤ Real.log (C.card : ℝ) ∧
      (C : Set (ι → Bool)).Pairwise (fun x y => Fintype.card ι ≤ 8 * hammingDist x y) := by
  classical
  have htwo := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  by_cases hsmall : Fintype.card ι ≤ 8
  · refine ⟨univ, ?_, ?_, fun _ _ _ _ hxy => ?_⟩
    · simpa [Fintype.card_fun] using Nat.pow_le_pow_right (by decide : 0 < 2) hm
    · simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
        Real.log_pow]
      nlinarith [mul_nonneg (show 0 ≤ (Fintype.card ι : ℝ) by positivity) htwo]
    · have hpos := hammingDist_pos.mpr hxy
      omega
  · obtain ⟨C, hs, hc⟩ := exists_covering_code (ι := ι) (by omega)
    have hlog := log_card_covering_code C hc
    refine ⟨C, ?_, ?_, hs⟩
    · obtain ⟨_, hx, _⟩ := hc (fun _ => false)
      have hpos : 0 < (C.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_, hx⟩
      have hm8 : (8 : ℝ) ≤ Fintype.card ι := by exact_mod_cast le_of_lt (not_le.mp hsmall)
      have h : Real.log ((2 : ℝ)^2) ≤ Real.log C.card := by
        rw [Real.log_pow]
        norm_num only [Nat.cast_ofNat]
        nlinarith [mul_nonneg (sub_nonneg.mpr hm8) htwo]
      have := (Real.log_le_log_iff (by norm_num) hpos).mp h
      exact_mod_cast (by norm_num at this ⊢; assumption : (4 : ℝ) ≤ C.card)
    · nlinarith [mul_nonneg (show 0 ≤ (Fintype.card ι : ℝ) by positivity) htwo]

private theorem sum_supported {p : ℕ} (T : Finset (Fin p)) (f : Fin p → ℝ)
    (hf : ∀ j, j ∉ T → f j = 0) : ∑ j, f j = ∑ j : T, f j := by
  rw [← Finset.sum_subset (subset_univ T) (fun j _ hj => hf j hj)]
  exact T.sum_subtype (fun _ => Iff.rfl) f

/-- An exponentially large set of unit directions on any prescribed support
of size at least two, in the ambient Euclidean norm used by the Fano reduction. -/
theorem exists_supported_sphericalPacking {p : ℕ} (T : Finset (Fin p)) (hm : 2 ≤ T.card) :
    ∃ (M : ℕ) (v : Fin M → Fin p → ℝ), 4 ≤ M ∧
      (Real.log 2 / 8) * (T.card : ℝ) ≤ Real.log (M : ℝ) ∧
      (∀ i j, j ∉ T → v i j = 0) ∧ (∀ i, v i ⬝ᵥ v i = 1) ∧
      ∀ i j, j ≠ i → 1 / 2 ≤ ‖(WithLp.toLp 2 (v j - v i) : Feature p)‖ ^ 2 := by
  classical
  obtain ⟨C, hfour, hlog, hsep⟩ := exists_binary_code (ι := T) (by simpa using hm)
  let w (i : Fin C.card) : T → Bool := (C.equivFin.symm i).val
  let a := (Real.sqrt T.card)⁻¹
  let s (b : Bool) := if b then a else -a
  let v (i : Fin C.card) (j : Fin p) : ℝ := if h : j ∈ T then s (w i ⟨j,h⟩) else 0
  have hoff (i j) (hj : j ∉ T) : v i j = 0 := by simp [v, hj]
  have hon (i) (j : T) : v i j = s (w i j) := by simp [v, j.property]
  have ha : a^2 * T.card = 1 := by
    have hpos : 0 < T.card := by omega
    rw [show a^2 = (T.card : ℝ)⁻¹ by simp [a, inv_pow, Real.sq_sqrt]]
    exact inv_mul_cancel₀ (by exact_mod_cast hpos.ne')
  refine ⟨C.card, v, hfour, by simpa using hlog, hoff, fun i => ?_, fun i j hji => ?_⟩
  · change ∑ k, v i k * v i k = 1
    rw [sum_supported T _ (fun k hk => by simp [hoff i k hk])]
    have hs (b : Bool) : s b * s b = a^2 := by cases b <;> simp [s, pow_two]
    simpa only [hon, hs, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm] using!
      (show a^2 * T.card = 1 from ha)
  · have hne : w j ≠ w i := fun heq => hji (C.equivFin.symm.injective (Subtype.ext heq))
    have hd : T.card ≤ 8 * hammingDist (w j) (w i) := by
      simpa using hsep (C.equivFin.symm j).property (C.equivFin.symm i).property hne
    have hd' : (T.card : ℝ) ≤ 8 * (hammingDist (w j) (w i) : ℝ) := by exact_mod_cast hd
    have hs (b d : Bool) : (s b - s d)^2 = if b ≠ d then 4 * a^2 else 0 := by
      cases b <;> cases d <;> simp [s] <;> ring
    rw [EuclideanSpace.real_norm_sq_eq]
    change 1 / 2 ≤ ∑ k, (v j k - v i k)^2
    rw [sum_supported T _ (fun k hk => by simp [hoff i k hk, hoff j k hk])]
    simp_rw [hon, hs]
    rw [← Finset.sum_filter]
    simp only [sum_const, nsmul_eq_mul]
    change 1 / 2 ≤ (hammingDist (w j) (w i) : ℝ) * (4 * a^2)
    nlinarith [mul_nonneg (sub_nonneg.mpr hd') (sq_nonneg a)]

end Papers.arxiv_2612_42617
