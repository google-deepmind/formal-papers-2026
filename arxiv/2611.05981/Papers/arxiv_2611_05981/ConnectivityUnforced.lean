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

public import Papers.arxiv_2611_05981.ConnectivityFlow
public import Papers.arxiv_2611_05981.EscapeUnforced
public import Papers.arxiv_2611_05981.RepairStarPacking

/-!
# Algorithm 2 with Algorithm 3 in the unforced-variable density range
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

open Finset

noncomputable section

open Filter Augmentation ConnectEvents Escape Spread LocalRepair

theorem unforced_density_le :
    ∀ᶠ k : ℕ in atTop, unforcedDensity k ≤ connectivityDensity k 1 := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1]
    with k hk hl
  change 1 ≤ Real.log (Real.log k) at hl
  have he := Real.one_le_rpow hl (by norm_num : (0 : ℝ) ≤ 1 / 16)
  have hi := (div_le_one (zero_lt_one.trans_le he)).mpr he
  rw [unforcedDensity, connectivityDensity, ite_eq_left hk, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (by linarith only [hi, hl]) (by positivity)

/-- Simultaneous repair guarantee of Lemma 7.4 in the unforced-variable range.
The walk length, degree limit and tree tolerance may be chosen arbitrarily. -/
theorem eventual_unforced_repair :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ unforcedDensity k → ∀ (z : Assignment n) (t D : ℕ) (η : ℝ),
      poissonMass (clauseWeight hkn)
        (repairFailureRate t (repairScale k) (regularSet n k D (repairScale k) η) (rule k) z) m ≤
          Real.exp (-(repairScale k ^ 8) * n) := by
  filter_upwards [eventual_repair_of_packing, eventual_star_packing, unforced_density_le,
    eventual_density (γ := 1) le_rfl] with k hr hs hd hd'
  filter_upwards [hr, hs] with n hr' hs'
  intro hkn m hm
  have ht := hm.trans (hd.trans hd'.2.1)
  exact hr' hkn m ht (hs' hkn m hm ht)

open scoped Classical in
/-- Success and giant-component conclusions of Theorem 1.1 for
`m/n ≤ 2^k (log k - 10 log log k) / k`. No repair or flow assumption remains.
The proof bounds path lengths, without asserting an end-to-end runtime bound. -/
theorem eventual_unforced_run :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ T : ℕ in atTop, ∃ b : ℕ, 0 < b ∧
      ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ, (m : ℝ) / n ≤ unforcedDensity k →
        1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
          Typical (drawFormula d) (runProbability hkn (rule k) b (T * n) d) (budget n m T b),
          drawMass hkn d := by
  filter_upwards [eventual_run_of_flow (γ := 1) le_rfl, eventual_unforced_flow,
    eventual_unforced_repair, unforced_density_le] with k hr hf hp hd
  obtain ⟨D, hD⟩ := hr.exists
  filter_upwards [hD] with T hT
  obtain ⟨b, hb, hlarge⟩ := hT
  refine ⟨b, hb, ?_⟩
  filter_upwards [hlarge, hp] with n hn hp'
  obtain ⟨hkn, hw⟩ := hn
  refine ⟨hkn, ?_⟩
  intro m hm
  exact hw m (hm.trans hd) (rule k) (fun _ ↦ ⟨hf n hkn m D hm,
    fun _ z ↦ hp' hkn m hm z (T * n) D (treeTolerance k)⟩)

end

end

end Papers.arxiv_2611_05981.Connectivity
