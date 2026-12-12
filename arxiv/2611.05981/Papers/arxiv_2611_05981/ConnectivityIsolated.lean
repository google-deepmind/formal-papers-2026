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
public import Papers.arxiv_2611_05981.EscapeIsolated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Connectivity from the repair estimate at lower densities

In the isolated-root range, all the local-update and walk hypotheses are
discharged. We state the remaining repair estimate directly in terms of the
Poisson law and the actual update schedule.
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

open Filter Finset Augmentation ConnectEvents Escape

private theorem isolated_density_le :
    ∀ᶠ k : ℕ in atTop, isolatedDensity k ≤ connectivityDensity k 1 := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1]
    with k hk hl
  change 1 ≤ Real.log (Real.log k) at hl
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hlog := Real.log_pos hk'
  have he := Real.one_le_rpow hl (by norm_num : (0 : ℝ) ≤ 1 / 16)
  have hi := (div_le_one (zero_lt_one.trans_le he)).mpr he
  rw [isolatedDensity, connectivityDensity, ite_eq_left (show 2 ≤ k by omega), ite_eq_left hk]
  calc
    _ ≤ (2 : ℝ) ^ k / k * Real.log k := by
      have h : (k : ℝ) ≤ 2 * (k : ℝ) ^ 3 := by
        linarith [le_self_pow₀ hk'.le (by decide : 3 ≠ 0)]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hi, hl]) (by positivity)

open scoped Classical in
/-- In the density range `2^k log(k) / (2 k³)` the success and component
conclusions of Theorem 1.1 require only the repair bound. -/
theorem eventual_run_of_repair :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ D : ℕ in atTop, ∀ᶠ T : ℕ in atTop, ∃ b : ℕ, 0 < b ∧
      ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ, (m : ℝ) / n ≤ isolatedDensity k →
        ∀ R : RepairRule n k, (1 ≤ m → ∀ z, poissonMass (clauseWeight hkn)
          (repairFailureRate (T * n) (repairScale k) (regular n k D) R z) m ≤
            Real.exp (-(repairScale k ^ 8) * n)) →
          1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
            Typical (drawFormula d) (runProbability hkn R b (T * n) d) (budget n m T b),
            drawMass hkn d := by
  filter_upwards [eventual_run_of_flow (γ := 1) le_rfl, eventual_isolated_flow,
    isolated_density_le] with k hr hf hd
  filter_upwards [hr] with D hD
  filter_upwards [hD] with T hT
  obtain ⟨b, hb, hlarge⟩ := hT
  refine ⟨b, hb, ?_⟩
  filter_upwards [hlarge] with n hn
  obtain ⟨hkn, hw⟩ := hn
  refine ⟨hkn, ?_⟩
  intro m hm R hi
  exact hw m (hm.trans hd) R (fun hp ↦ ⟨hf n hkn m D hm, fun _ ↦ hi hp⟩)

end

end Papers.arxiv_2611_05981.Connectivity
