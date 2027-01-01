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

public import Papers.arxiv_2611_05981.FlowScoreUpdate

/-!
# Root flow of the planted finite-depth Poisson tree
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Real Filter Finset TreeFlow SoftField Reveal

variable {d r : ℕ} {S : Finset (Shape d)} {θ μ : ℝ}

/-- Only the all-false pattern is excluded at a planted clause. -/
theorem satisfied_card (d : ℕ) : (satisfied d).card = 2 ^ (d + 1) - 1 := by
  have he : satisfied d = univ.erase (false, ∅) := by
    ext ⟨b, s⟩
    cases b
    · simp [satisfied, truths, Nat.one_le_iff_ne_zero]
    · rw [satisfied, mem_filter, mem_erase]
      simp [truths]
  rw [he, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_finset, Fintype.card_fin, pow_succ']

/-- Conditional on its Poisson length, an ordered row has independent uniform
satisfied patterns. The children subsequently carry independent subtrees. -/
theorem planted_row (d : ℕ) (μ : ℝ) (s : Cloud ↥(satisfied d)) :
    weight (fun _ : ↥(satisfied d) ↦ μ) s =
      exp (-(((2 : ℝ) ^ (d + 1) - 1) * μ)) / s.1.factorial *
        (((2 : ℝ) ^ (d + 1) - 1) * μ) ^ s.1 *
          (((2 : ℝ) ^ (d + 1) - 1)⁻¹) ^ s.1 := by
  have hp : 0 < (2 : ℝ) ^ (d + 1) - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have ht : (∑' _ : ↥(satisfied d), μ) = ((2 : ℝ) ^ (d + 1) - 1) * μ := by
    rw [tsum_fintype, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, satisfied_card,
      Nat.cast_sub (by exact one_le_pow₀ (by decide)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
  rw [weight, ht, prod_const, card_univ, Fintype.card_fin, mul_assoc, ← mul_pow]
  field_simp

/-- Expected normalized movement of the root in Algorithm 1. Each ordered
sample is converted into its finite indexed formula before applying the update. -/
@[expose] def expectedFlow (S : Finset (Shape d)) (k : ℕ) (μ θ : ℝ) (r : ℕ) :=
  ∑' w : Plain S r, mass S μ (r + 1) w * spinAverage k θ w

theorem flow_ge (hs : Admissible S) (hμ : 0 ≤ μ) (hp : θ ∈ Set.Icc (0 : ℝ) 1)
    (k r : ℕ) : mean S k μ θ r ≤ expectedFlow S k μ θ r := by
  have hn (w : Plain S r) : 0 ≤ mass S μ (r + 1) w := mass_nonneg S hμ (r + 1) w
  have hf : Summable fun w : Plain S r ↦ mass S μ (r + 1) w * spinAverage k θ w :=
    Summable.of_nonneg_of_le (fun w ↦ mul_nonneg (hn w)
      ((average_unit hp k w).1.trans (spinAverage_bounds hs hp k w).1))
      (fun w ↦ mul_le_of_le_one_right (hn w) (spinAverage_bounds hs hp k w).2)
      (mass_sum S hμ (r + 1)).summable
  exact hasSum_le (fun w ↦ mul_le_mul_of_nonneg_left (spinAverage_bounds hs hp k w).1 (hn w))
    (average_sum S hμ hp k r) hf.hasSum

/-- Theorem 4.8(iii). A single depth L = r + 1 and coin work for the
full planted tree and for its active-pattern version. -/
theorem eventual_flow :
    ∀ᶠ k : ℕ in atTop, ∀ μ : ℝ, 0 ≤ μ →
      μ ≤ log k + log (log k) + gammaStar - 1 / log (log k) ^ (1 / 16 : ℝ) + 1 / log k →
      ∃ (r : ℕ) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 ∧
        (r : ℝ) + 1 ≤ (2 * (depthConstant + 1) + 3) * log (log k) ^ (1 / 16 : ℝ) ∧
        log k ^ 10 / k ≤ expectedFlow (satisfied (k - 1)) k μ θ r ∧
        log k ^ 10 / k ≤ expectedFlow (active (k - 1)) k μ θ r := by
  filter_upwards [eventual_gain] with k hk
  intro μ hμ ht
  obtain ⟨r, θ, hp, hr, hs, ha⟩ := hk μ hμ ht
  exact ⟨r, θ, hp, hr, hs.trans (flow_ge (satisfied_admissible _) hμ hp k r),
    ha.trans (flow_ge (active_admissible _) hμ hp k r)⟩

end

end

end Papers.arxiv_2611_05981.FlowScore
