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

public import Papers.arxiv_2611_05981.SoftFieldBound
import Mathlib.Tactic.Linarith

/-!
# Divergence below the scalar critical parameter in Theorem 4.4

Unboundedness gives a crossing of every sufficiently large level. The
tangent to the exponential at `log 4` prevents any later return below that
level. This argument does not require global monotonicity of the iterates.
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

open Filter

/-- Once an iterate is at least twenty, each further step gains at
least one, uniformly in the parameter up to one. -/
theorem large_step {u h γ : ℝ} (hu : 20 ≤ u) (hh : 1 / 2 * u ≤ h) (hγ : γ ≤ 1) :
    u + 1 ≤ Real.exp (h - γ) := by
  have ht := Real.add_one_le_exp (h - γ - Real.log 4)
  rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 4)] at ht
  linarith only [hu, hh, hγ, ht, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

/-- Supercritical divergence from the scalar soft-field inequalities.
The parameter is below the infimum of those with bounded iterates. -/
theorem divergence (M H : ℝ → ℕ → ℝ) (hzero : ∀ γ, M γ 0 = 0)
    (hstep : ∀ γ r, M γ (r + 1) = Real.exp (H γ r - γ))
    (hh : ∀ γ r, 1 / 2 * M γ r ≤ H γ r ∧ H γ r ≤ M γ r)
    {γ : ℝ} (hg : γ < critical M) :
    Tendsto (M γ) atTop atTop ∧ Tendsto (H γ) atTop atTop := by
  have hγ := hg.le.trans (critical_bounds M H hzero hstep hh).2
  have reach (a : ℝ) : ∃ r, a ≤ M γ r := by
    by_contra! h
    have hb : γ ∈ bounded M := by
      refine ⟨a, ?_⟩
      rintro _ ⟨r, rfl⟩
      exact (h r).le
    exact hg.not_ge (csInf_le ⟨_, lower_bound M H hzero hstep hh⟩ hb)
  have rise : Tendsto (M γ) atTop atTop := by
    refine tendsto_atTop.mpr fun a ↦ ?_
    obtain ⟨r, hr⟩ := reach (max 20 a)
    filter_upwards [eventually_ge_atTop r] with i hi
    refine (le_max_right 20 a).trans ?_
    induction i, hi using Nat.le_induction with
    | base => exact hr
    | succ i _ ih =>
      rw [hstep]
      exact (ih.trans (le_add_of_nonneg_right zero_le_one)).trans
        (large_step ((le_max_left _ _).trans ih) (hh γ i).1 hγ)
  refine ⟨rise, tendsto_atTop.mpr fun a ↦ ?_⟩
  filter_upwards [rise.eventually_ge_atTop (2 * a)] with i hi
  linarith only [hi, (hh γ i).1]

end

end Papers.arxiv_2611_05981.SoftField
