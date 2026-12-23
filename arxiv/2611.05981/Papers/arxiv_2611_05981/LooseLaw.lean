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

public import Papers.arxiv_2611_05981.LooseJoint

/-!
# Simultaneous high-probability reversal and local routing
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

open Connectivity LocalRepair
open Filter

variable {k n m : ℕ} {d : FormulaDraw n k m} {x : Assignment n} {a : ℝ}

theorem errors (hn : 4 ≤ n) (ha : a ≤ 1 / (n : ℝ) ^ 8) :
    1 / (n : ℝ) ^ 4 + a + 1 / (n : ℝ) ^ 6 + 2 * n * (2 / (n : ℝ) ^ 5) ≤
      1 / (2 * (n : ℝ)) := by
  have ht : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith only [ht]
  have hs (j : ℕ) (hj : 4 ≤ j) : 1 / (n : ℝ) ^ j ≤ 1 / (n : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith only [ht]) hj)
  have he : 2 * n * (2 / (n : ℝ) ^ 5) = 4 / (n : ℝ) ^ 4 := by field_simp; norm_num
  refine le_trans (b := 7 / (n : ℝ) ^ 4) ?_ ?_
  · rw [he]
    refine (add_le_add (add_le_add (add_le_add le_rfl
      (ha.trans (hs 8 (by decide)))) (hs 6 (by decide))) le_rfl).trans_eq ?_
    rw [← add_div, ← add_div, ← add_div]
    norm_num
  · field_simp
    nlinarith only [pow_le_pow_left₀ (by norm_num) ht 3]

open scoped Classical in
theorem joint_transfer (hk : Scale k) (hn : Budget n k) (h : k ≤ n) (m : ℕ)
    (ha : exp (-(repairScale k ^ 8 / 4) * n) ≤ 1 / (2 * (n : ℝ))) :
    (∑ d : FormulaDraw n k m with CountCut d, drawMass h d) ≤
      (∑ d : FormulaDraw n k m with Joint d, drawMass h d) +
      (∑ d : FormulaDraw n k m with CountCut d ∧ ¬LocalTypical (repairScale k) d,
        drawMass h d) +
      (∑ d : FormulaDraw n k m with ¬Low (drawFormula d) (cap n), drawMass h d) +
      2 * (n : ℝ) * cutMass h (excluded (m := m)) := by
  rw [cutMass_eq, sum_filter, sum_filter, sum_filter, sum_filter, sum_filter, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun d _ ↦ ?_
  have hw := (drawMass_pos h d).le
  have hp := hn.pos
  have hr : 0 ≤ 2 * (n : ℝ) * (drawMass h d * fraction d) :=
    mul_nonneg (by positivity) (mul_nonneg hw (fraction_nonneg d))
  by_cases hc : CountCut d
  · by_cases hl : LocalTypical (repairScale k) d
    · by_cases hd : Low (drawFormula d) (cap n)
      · simp only [hc, hl, hd, not_true_eq_false, true_and, ↓reduceIte, add_zero]
        change _ ≤ _ + 2 * (n : ℝ) * (drawMass h d * fraction d)
        split
        · exact le_add_of_nonneg_right hr
        next hj =>
          have hf : 1 / (2 * (n : ℝ)) < fraction d :=
            lt_of_not_ge fun he ↦ hj (joint_of_fraction hk hn ha hd hl he)
          have he := mul_le_mul_of_nonneg_left ((div_lt_iff₀ (by positivity)).mp hf).le hw
          linarith only [he]
      · unfold fraction at hr
        simp only [hc, hd, hl, true_and, not_true_eq_false, not_false_eq_true, ↓reduceIte]
        split <;> linarith only [hw, hr]
    · unfold fraction at hr
      simp only [hc, hl, true_and, not_false_eq_true, ↓reduceIte]
      split_ifs <;> linarith only [hw, hr]
  · simp only [hc, false_and, ↓reduceIte, mul_zero, add_zero]
    split_ifs <;> linarith only [hw]

open scoped Classical in
/-- Both path and probability conclusions of Theorem 1.3(a,b) at the slightly
larger repair density. The runtime bounds are separate. -/
theorem eventual_joint :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∃ h : k ≤ n, ∀ m : ℕ,
      (m : ℝ) / n ≤ repairDensity k →
        1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with Joint d, drawMass h d := by
  filter_upwards [eventual_scale, eventual_excluded, eventual_local, solution_count_lower]
    with k hk he hl hc
  have hp := (repairScale_bounds hk.hk).1
  filter_upwards [eventual_budget hk, eventual_degree hk, he, hl,
    hc (fun _ ↦ 0) tendsto_const_nhds,
    exp_small (show 0 < repairScale k ^ 8 / 4 by positivity), eventually_ge_atTop 4]
    with n hn hd he' hl' hc' ha hs
  obtain ⟨h, hl'⟩ := hl'
  obtain ⟨_, hc'⟩ := hc'
  refine ⟨h, fun m hm ↦ ?_⟩
  have hc'' := (hc' m (by rw [add_zero]; exact hm.trans (repair_le_count hk.toLarge))).1
  have hr := errors hs ha
  have hb : exp (-(repairScale k ^ 8 / 4) * n) ≤ 1 / (2 * (n : ℝ)) := by
    refine le_trans ?_ hr
    exact ((le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  have ht := joint_transfer hk hn h m hb
  have hj := mul_le_mul_of_nonneg_left (he' h m hm) (by positivity : 0 ≤ 2 * (n : ℝ))
  have hz : 1 / (n : ℝ) = 2 * (1 / (2 * (n : ℝ))) := by
    have := hn.pos
    field_simp
  linarith only [ht, hj, (hl' m hm).1, hd h m hm, hc'', hr, hz]

open scoped Classical in
theorem looseness_paths :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∃ h : k ≤ n, ∀ m : ℕ,
      (m : ℝ) / n ≤ loosenessLower k →
        1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with Joint d, drawMass h d := by
  filter_upwards [eventual_joint, eventually_ge_atTop 2] with k ht hk
  filter_upwards [ht] with n hn
  obtain ⟨h, he⟩ := hn
  exact ⟨h, fun m hm ↦ he m (hm.trans (loosenessLower_le hk))⟩

end

end

end Papers.arxiv_2611_05981.Looseness
