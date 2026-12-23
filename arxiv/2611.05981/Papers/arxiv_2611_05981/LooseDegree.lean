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
public import Papers.arxiv_2611_05981.TreeDegreeMoment

/-!
# The degree cutoff in the initial scan fails with small probability
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

open Filter

variable {k n m : ℕ} {d : FormulaDraw n k m} {x : Assignment n} {a : ℝ}

open AuxiliaryCore

theorem degree_moment (hk : 1 ≤ k) (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n) (v : Fin n) :
    (∑ d : FormulaDraw n k m, drawMass hkn d *
      (4 : ℝ) ^ (incidentClauses (drawFormula d) univ v).card) ≤
        Real.exp (2 ^ k * (3 * (k : ℝ))) := by
  have hi {r : ℕ} (F : Formula n r) : incidentClauses F univ v = incident F {v} := by
    ext j
    simp [incidentClauses, incident]
  refine le_trans ?_ (degree_four_moment hk hkn v)
  simp_rw [hi]
  rw [incident_pgf, incident_pgf]
  have hp : 0 ≤ hitMass k {v} := by unfold hitMass; positivity
  refine pow_le_pow_right₀ (le_add_of_nonneg_right ?_) hm
  exact mul_nonneg (by norm_num) hp

open scoped Classical in
theorem degree_risk (hk : 1 ≤ k) (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n)
    (hn : Real.exp (2 ^ k * (3 * (k : ℝ))) ≤ n) :
    (∑ d : FormulaDraw n k m with ¬Low (drawFormula d) (cap n), drawMass hkn d) ≤
      1 / (n : ℝ) ^ 6 := by
  have hp : 0 < (n : ℝ) := (exp_pos _).trans_le hn
  let f (d : FormulaDraw n k m) (v : Fin n) :=
    (4 : ℝ) ^ (incidentClauses (drawFormula d) univ v).card
  have hpos (d) (v) : 0 ≤ f d v := by unfold f; positivity
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) ^ 8 by positivity)
  calc
    _ ≤ ∑ d, drawMass hkn d * ∑ v, f d v := by
      rw [sum_filter, mul_sum]
      refine sum_le_sum fun d _ ↦ ?_
      split
      next he =>
        obtain ⟨v, hv⟩ := not_forall.mp he
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ((cap_tail n).trans ?_) (drawMass_pos _ _).le
        exact le_trans (b := f d v) (pow_le_pow_right₀ (by norm_num) (not_le.mp hv).le)
          (single_le_sum (fun u _ ↦ hpos d u) (mem_univ v))
      next =>
        rw [mul_zero]
        exact mul_nonneg (drawMass_pos _ _).le (sum_nonneg fun v _ ↦ hpos d v)
    _ ≤ ∑ _ : Fin n, (n : ℝ) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_le_sum fun v _ ↦ (degree_moment hk hkn hm v).trans hn
    _ = (n : ℝ) ^ 8 * (1 / (n : ℝ) ^ 6) := by
      rw [sum_const, card_fin, nsmul_eq_mul]
      field_simp

open scoped Classical in
theorem eventual_degree (hk : Scale k) :
    ∀ᶠ n : ℕ in atTop, ∀ (h : k ≤ n) (m : ℕ), (m : ℝ) / n ≤ repairDensity k →
      (∑ d : FormulaDraw n k m with ¬Low (drawFormula d) (cap n), drawMass h d) ≤
        1 / (n : ℝ) ^ 6 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (exp (2 ^ k * (3 * (k : ℝ)))), eventually_gt_atTop 0] with n hn hp
  exact fun h m hm ↦ degree_risk (by have := hk.hk; omega) h
    (LocalRepair.capacity hk.toLarge hp hm) hn

end

end

end Papers.arxiv_2611_05981.Looseness
