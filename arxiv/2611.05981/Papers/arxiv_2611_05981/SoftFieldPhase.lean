module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.SoftFieldCritical
public import Papers.arxiv_2611_05981.SoftFieldGap
public import Papers.arxiv_2611_05981.SoftFieldEscape


/-!
# An explicit interval for the threshold and divergence below it
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

open Filter

/-- An explicit parameter with bounded iterates, strictly below one. -/
@[expose] def upper := 1 - exp (-1) * (1 - c₀)

theorem upper_lt_one : upper < 1 :=
  sub_lt_self _ (mul_pos (exp_pos _) (sub_pos.mpr c₀_lt_one))

theorem upper_nonneg : 0 ≤ upper := by
  have he : exp (-1) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  exact sub_nonneg.mpr ((mul_le_of_le_one_left (sub_nonneg.mpr c₀_lt_one.le) he).trans
    (sub_le_self _ c₀_pos.le))

/-- The potential has a uniform deficit at every positive depth. -/
theorem potential_gap (γ : ℝ) (r : ℕ) :
    exp (-γ) * (1 - c₀) ≤ M γ (r + 1) - H γ (r + 1) :=
  update_gap (fields_regular γ r) (exp_pos _).le

theorem bounded_at_upper :
    ∀ r, M upper r ≤ 1 ∧ H upper r ≤ upper := by
  intro r
  induction r with
  | zero =>
    rw [M_zero, H_zero]
    exact ⟨zero_le_one, upper_nonneg⟩
  | succ r ih =>
    have h : M upper (r + 1) ≤ 1 := by
      rw [M_step, exp_le_one_iff]
      exact sub_nonpos.mpr ih.2
    have hd := (mul_le_mul_of_nonneg_right
      (exp_monotone (neg_le_neg upper_lt_one.le)) (sub_nonneg.mpr c₀_lt_one.le)).trans
        (potential_gap upper r)
    exact ⟨h, le_trans (le_sub_comm.mp hd) (sub_le_sub h le_rfl)⟩

theorem gammaStar_le_upper : gammaStar ≤ upper := by
  have hl := lower_bound M H M_zero M_step H_bounds
  refine csInf_le (s := bounded M) ⟨_, hl⟩ ⟨1, ?_⟩
  rintro _ ⟨r, rfl⟩
  exact (bounded_at_upper r).1

theorem gammaStar_lt_one : gammaStar < 1 := gammaStar_le_upper.trans_lt upper_lt_one

/-- The unbounded side of Theorem 4.4. Both scalar iterates escape to
infinity, without an assumption of monotonicity. -/
theorem supercritical {γ : ℝ} (h : γ < gammaStar) :
    Tendsto (M γ) atTop atTop ∧ Tendsto (H γ) atTop atTop :=
  divergence M H M_zero M_step H_bounds h

/-- Evolution of the scaled unfrozen probability from the same boundary. -/
theorem fields_u (γ : ℝ) (r : ℕ) :
    (fields γ (r + 1)).u = exp ((fields γ r).u - γ) := by
  rw [fields, update_u (fields_regular γ r), ← exp_add, add_comm, sub_eq_add_neg]

end

end

end Papers.arxiv_2611_05981.SoftField
