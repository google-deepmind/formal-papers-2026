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

public import Papers.arxiv_2612_42617.PolynomialCount

/-! # A polynomial spectrum with a prescribed count at a tuning threshold -/

@[expose] public section

namespace Papers.arxiv_2612_42617

/-- Raising the first ceil(K x^(-1/a)) eigenvalues to at least x preserves a
uniform polynomial envelope. The increase is visible to the inclusive count
at x while every count strictly above x agrees with the original spectrum. -/
theorem polynomial_exists_tuning_spectrum {p : ℕ} {a L U K x : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hLU : L ≤ U) (hK : 1 ≤ K) (hx : 0 < x) (hx₁ : x ≤ 1)
    (hcap : ⌈K * x ^ (-a⁻¹)⌉₊ ≤ p) :
    ∃ z : Fin p → ℝ, HasPolynomialSpectrum z a L (max U ((K+1)^a)) ∧
      K*x^(-a⁻¹) ≤ (eigenvalueCountAt z x : ℝ) ∧
      ∀ s, x < s → (eigenvalueCountAt z s : ℝ) ≤ (U/s)^a⁻¹ := by
  let y := x^(-a⁻¹)
  let k := ⌈K*y⌉₊
  let base : Fin p → ℝ := fun i => U * ((i.val+1 : ℕ) : ℝ)^(-a)
  let z : Fin p → ℝ := fun i => if i.val < k then max (base i) x else base i
  have hy : 1 ≤ y := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx₁ (by simp [ha.le])
  have hy₀ := zero_lt_one.trans_le hy
  have hK₀ := zero_lt_one.trans_le hK
  have hKy : (k : ℝ) ≤ (K+1)*y := by
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hK₀.le hy₀.le)
    dsimp [k]
    linarith
  have hyPow : y^a = x⁻¹ := by
    dsimp only [y]
    rw [← Real.rpow_mul hx.le, show -a⁻¹*a = -1 by field_simp, Real.rpow_neg_one]
  have hbase : HasPolynomialSpectrum base a L U := fun i =>
    ⟨mul_le_mul_of_nonneg_right hLU (by positivity), le_rfl⟩
  have hxupper (i : Fin p) (hi : i.val < k) :
      x ≤ (K+1)^a * ((i.val+1:ℕ):ℝ)^(-a) := by
    let j := ((i.val+1:ℕ):ℝ)
    have hj : 0 < j := by dsimp [j]; positivity
    have hjk : j ≤ (k:ℝ) := by dsimp only [j]; exact_mod_cast Nat.succ_le_of_lt hi
    have hjpow := Real.rpow_le_rpow hj.le (hjk.trans hKy) ha.le
    rw [Real.mul_rpow (by positivity) hy₀.le, hyPow] at hjpow
    change x ≤ (K+1)^a*j^(-a)
    rw [Real.rpow_neg hj.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hj _)]
    calc
      x*j^a ≤ x*((K+1)^a*x⁻¹) := mul_le_mul_of_nonneg_left hjpow hx.le
      _ = _ := by field_simp
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i
    have hupper := mul_le_mul_of_nonneg_right (le_max_left U ((K+1)^a))
      (Real.rpow_nonneg (Nat.cast_nonneg (i.val+1)) (-a))
    by_cases hk : i.val < k
    · simp only [z, ite_eq_left hk]
      refine ⟨(hbase i).1.trans (le_max_left ..), max_le hupper ?_⟩
      exact (hxupper i hk).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
    · simp only [z, ite_eq_right hk]
      exact ⟨(hbase i).1, hupper⟩
  · let active := (Finset.univ.filter fun i => x ≤ z i).map Fin.valEmbedding
    have hsub : Finset.range k ⊆ active := by
      intro j hj
      have hjk := Finset.mem_range.mp hj
      let i : Fin p := ⟨j, lt_of_lt_of_le hjk hcap⟩
      refine Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simpa only [z, ite_eq_left (show i.val < k from hjk)] using le_max_right (base i) x
    have hcount : k ≤ eigenvalueCountAt z x := by
      simpa [active, eigenvalueCountAt] using Finset.card_le_card hsub
    exact (Nat.le_ceil (K*y)).trans (by exact_mod_cast hcount)
  · intro s hs
    have heq : eigenvalueCountAt z s = eigenvalueCountAt base s := by
      unfold eigenvalueCountAt
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro i _
      by_cases hk : i.val < k <;> simp [z, hk, le_max_iff, not_le.mpr hs]
    rw [heq]
    exact (polynomial_count_upper hbase ha (hL.trans_le hLU) (hx.trans hs)).trans (min_le_right ..)

end Papers.arxiv_2612_42617
