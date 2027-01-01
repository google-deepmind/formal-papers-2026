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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! # Finite power sums for polynomial fixed-instance rates -/

@[expose] public section

open Set MeasureTheory

namespace Papers.arxiv_2612_42617

/-- Scale of the sum of the first `m` terms of `j^(s-1)` with one-based indices. -/
noncomputable def polynomialHeadRate (s : ℝ) (m : ℕ) : ℝ :=
  if 0 < s then (m : ℝ)^s else if s = 0 then 1 + Real.log m else 1

private theorem firstTerm_le_head (s : ℝ) {m : ℕ} (hm : 0 < m) :
    1 ≤ ∑ j ∈ Finset.range m, ((j+1 : ℕ) : ℝ)^(s-1) := by
  have h := Finset.single_le_sum (f := fun j : ℕ => ((j+1 : ℕ) : ℝ)^(s-1))
    (fun j _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.mem_range.mpr hm)
  simpa using h

private theorem head_rpow_integral {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∫ x in (0:ℝ)..m, x^(s-1) = (m:ℝ)^s/s := by
  rw [integral_rpow (Or.inl (by linarith : -1 < s-1)), sub_add_cancel,
    Real.zero_rpow hs.ne', sub_zero]

private theorem head_rpow_level {s : ℝ} {m : ℕ} (hm : 0 < m) :
    ∑ _j ∈ Finset.range m, (m:ℝ)^(s-1) = (m:ℝ)^s := by
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  conv_lhs => lhs; rw [← Real.rpow_one (m:ℝ)]
  rw [← Real.rpow_add hmp]
  congr 1
  ring

private theorem head_positive (s : ℝ) (hs : 0 < s) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ m : ℕ, 0 < m →
      l*(m:ℝ)^s ≤ ∑ j ∈ Finset.range m, ((j+1 : ℕ) : ℝ)^(s-1) ∧
      (∑ j ∈ Finset.range m, ((j+1 : ℕ) : ℝ)^(s-1)) ≤ u*(m:ℝ)^s := by
  by_cases h : 1 ≤ s
  · refine ⟨s⁻¹,1,inv_pos.mpr hs,zero_lt_one,?_⟩
    intro m hm
    have hmono : MonotoneOn (fun x : ℝ => x^(s-1)) (Icc 0 (0+m)) :=
      fun _ hx _ _ hxy => Real.rpow_le_rpow hx.1 hxy (sub_nonneg.mpr h)
    have hint := hmono.integral_le_sum (a:=m)
    simp only [zero_add, head_rpow_integral hs] at hint
    refine ⟨by simpa only [div_eq_inv_mul] using hint, ?_⟩
    rw [one_mul, ← head_rpow_level (s:=s) hm]
    apply Finset.sum_le_sum
    intro j hj
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Finset.mem_range.mp hj)
      (sub_nonneg.mpr h)
  · refine ⟨1,s⁻¹,zero_lt_one,inv_pos.mpr hs,?_⟩
    intro m hm
    have hanti : AntitoneOn (fun x : ℝ => x^(s-1)) (Ioc 0 (0+m)) :=
      fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos hx.1 hxy (by linarith)
    have hint := hanti.sum_le_integral_of_integrableOn (a:=m)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by simp : 0 ≤ 0+(m:ℝ))).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s-1)))
    simp only [zero_add, head_rpow_integral hs] at hint
    refine ⟨?_, by simpa only [div_eq_inv_mul] using hint⟩
    rw [one_mul, ← head_rpow_level (s:=s) hm]
    apply Finset.sum_le_sum
    intro j hj
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Finset.mem_range.mp hj) (by linarith)

private theorem head_critical {m : ℕ} (hm : 0 < m) :
    (1+Real.log m)/2 ≤ ∑ j ∈ Finset.range m, ((j+1:ℕ):ℝ)^((0:ℝ)-1) ∧
    (∑ j ∈ Finset.range m, ((j+1:ℕ):ℝ)^((0:ℝ)-1)) ≤ 1+Real.log m := by
  have heq : (∑ j ∈ Finset.range m, ((j+1:ℕ):ℝ)^((0:ℝ)-1)) = (harmonic m : ℝ) := by
    simp [harmonic, Real.rpow_neg_one]
  have h₁ := firstTerm_le_head 0 hm
  rw [heq] at h₁ ⊢
  have h₂ : Real.log m ≤ (harmonic m : ℝ) :=
    (Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast Nat.le_succ m)).trans
      (log_add_one_le_harmonic m)
  exact ⟨by linarith, harmonic_le_one_add_log m⟩

/-- The comparison constants are uniform in the (possibly small) finite cutoff. -/
theorem polynomial_head_sum_bounds (s : ℝ) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ m : ℕ, 0 < m →
      l * polynomialHeadRate s m ≤ ∑ j ∈ Finset.range m, ((j+1:ℕ):ℝ)^(s-1) ∧
      (∑ j ∈ Finset.range m, ((j+1:ℕ):ℝ)^(s-1)) ≤ u * polynomialHeadRate s m := by
  rcases lt_trichotomy 0 s with hs | rfl | hs
  · simpa only [polynomialHeadRate, ite_eq_left hs] using head_positive s hs
  · refine ⟨1/2,1,by norm_num,zero_lt_one,?_⟩
    intro m hm
    simpa [polynomialHeadRate, div_eq_mul_inv, mul_comm] using head_critical hm
  · let f := fun j : ℕ => ((j+1:ℕ):ℝ)^(s-1)
    have hf : Summable f := (Real.summable_nat_rpow.mpr (by linarith : s-1 < -1)).comp_injective
      (i:=Nat.succ) Nat.succ_injective
    have h₁ : 1 ≤ ∑' j, f j := (firstTerm_le_head s (m:=1) (by decide)).trans
      (hf.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
    refine ⟨1, ∑' j, f j, zero_lt_one, zero_lt_one.trans_le h₁, ?_⟩
    intro m hm
    simpa [polynomialHeadRate, not_lt.mpr hs.le, hs.ne, f] using
      And.intro (firstTerm_le_head s hm) (hf.sum_le_tsum (Finset.range m)
        (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))

end Papers.arxiv_2612_42617
