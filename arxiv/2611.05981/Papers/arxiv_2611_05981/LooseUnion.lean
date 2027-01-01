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

public import Papers.arxiv_2611_05981.LooseBudget

/-!
# The joint probability of excessive incidence or an obstructed exploration
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

open Filter

variable {k n m : ℕ} {d : FormulaDraw n k m} {x : Assignment n} {a : ℝ}

theorem exp_small (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, exp (-a * n) ≤ 1 / (n : ℝ) ^ 8 := by
  filter_upwards [log_size (show 0 < 8 / a by positivity), eventually_gt_atTop 0] with n h hn
  rw [div_div_eq_mul_div] at h
  rw [neg_mul, exp_neg, one_div, inv_le_inv₀ (exp_pos _) (by positivity),
    ← Real.log_le_log_iff (by positivity) (exp_pos _), log_exp, log_pow]
  norm_num
  linarith only [h]

/-- An obstruction for at least one requested root. -/
@[expose] def blocked (d : FormulaDraw n k m) (x : Assignment n) :=
  ∃ v, Obstruction.event (rounds n k + 1) v d x

/-- The excluded solutions. The degree test depends only on the formula. -/
@[expose] def excluded (d : FormulaDraw n k m) (x : Assignment n) :=
  unsafeSet k (drawFormula d) x ∨ blocked d x

theorem eventual_blocked :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (h : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ repairDensity k →
        cutMass h (blocked (m := m)) ≤ 3 / (n : ℝ) ^ 7 := by
  filter_upwards [eventual_scale, obstructed_trees] with k hk ho
  have hp := hk.kpos
  filter_upwards [ho, eventual_budget hk, exp_small
    (show 0 < 1 / (k : ℝ) ^ (9 * ⌈log k ^ 6⌉₊) by positivity)] with n he hn ht
  intro h m hm
  have hpos := hn.pos
  have hex : exp (-loss n k) ≤ 1 / (n : ℝ) ^ 8 := by
    rw [loss, div_eq_inv_mul]
    rwa [one_div, neg_mul] at ht
  refine le_trans (cutMass_union h univ (Obstruction.event (rounds n k + 1))
    (fun d x hx ↦ ?_)) ?_
  · obtain ⟨v, hv⟩ := hx
    exact ⟨v, mem_univ _, hv⟩
  calc
    _ ≤ ∑ _ : Fin n, (2 / (n : ℝ) ^ 8 + 1 / (n : ℝ) ^ 8) := by
      refine sum_le_sum fun v _ ↦ (he h m _ v hm hn.lower hn.upper).trans ?_
      exact add_le_add (div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (rounds_tail hk.hk)) hex
    _ = 3 / (n : ℝ) ^ 7 := by
      rw [sum_const, card_fin, nsmul_eq_mul]
      field_simp
      ring

theorem eventual_excluded :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (h : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ repairDensity k →
        cutMass h (excluded (m := m)) ≤ 2 / (n : ℝ) ^ 5 := by
  filter_upwards [eventual_blocked, eventual_unsafe] with k hb hu
  filter_upwards [hb, hu, eventually_ge_atTop 2] with n hb' hu' hn
  intro h m hm
  have hp : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  refine (cutMass_add h (fun d x hx ↦ hx)).trans
    ((add_le_add ((cutMass_le h _).trans (hu' h m hm)) (hb' h m hm)).trans ?_)
  have he : 0 < (n : ℝ) := by linarith
  field_simp
  nlinarith

end

end

end Papers.arxiv_2611_05981.Looseness
