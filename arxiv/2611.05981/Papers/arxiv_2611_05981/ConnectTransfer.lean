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

public import Papers.arxiv_2611_05981.ConnectTransferEvents
public import Papers.arxiv_2611_05981.ConnectTransferBound

/-!
# Conditional transfer in the proof of Theorem 1.1

The two simultaneous estimates are applied directly under the original model.
The bounds on exceptional clauses and repairs are first combined under the
Poisson law and then transferred to uniform pairs. The input event estimates,
path construction, solution-count tail and numerical absorption remain explicit.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset Augmentation

variable {n k m b t L : ℕ} {ρ : ℝ}

open scoped Classical in
/-- The finite bound for the expected failure probability on the cutoff event.
The success probability averages good runs, including their shared updates. -/
theorem connect_mean_le (hk : 2 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m)
    (hα : (m : ℝ) / n ≤ 2 ^ k / 512) (E : ConnectEvents n k b t)
    (h : E.Bounds hkn m ρ) :
    (∑ d : FormulaDraw n k m with CountCut d,
      drawMass hkn d * pairFailure (drawFormula d) (E.success hkn d)) ≤
      connectBound n k m b ρ := by
  have hk' : 0 < k := by omega
  have hn := hk'.trans_le hkn
  refine (cutoff_mean_le_split hk' hkn (u := fun d ↦ ∑ i, E.originalRate hkn d i)
    (f := E.repairRate) (fun d ↦ sum_nonneg fun i _ ↦ E.originalRate_nonneg hkn d i)
    (fun d x _ _ ↦ E.failure_le hn hkn d x)).trans ?_
  exact add_le_add h.original (poissonToUniform hk hkn hm hα E.repairRate_mem h.poisson)

open scoped Classical in
/-- Final Markov and giant-component steps for the three good events of §7. -/
theorem typical_of_connect_bounds (hk : 2 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m)
    (hα : (m : ℝ) / n ≤ 2 ^ k / 512) (E : ConnectEvents n k b t)
    (h : E.Bounds hkn m ρ) (hpaths : E.ShortPaths m L)
    (hcount : ∑ d : FormulaDraw n k m with ¬ CountCut d, drawMass hkn d ≤ 1 / (2 * (n : ℝ)))
    (herror : connectBound n k m b ρ ≤ 1 / (4 * (n : ℝ) ^ 2)) :
    1 - 1 / (n : ℝ) ≤
      ∑ d : FormulaDraw n k m with Typical (drawFormula d) (E.success hkn d) L,
        drawMass hkn d :=
  typical_connectivity (by omega) hkn (E.success hkn)
    (fun d σ _ τ _ ↦ E.success_mem hkn d σ τ) (E.success_sound hkn hpaths) hcount
    ((connect_mean_le hk hkn hm hα E h).trans herror)

end

end Papers.arxiv_2611_05981
