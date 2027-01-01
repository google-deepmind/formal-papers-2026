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

public import Papers.arxiv_2611_05981.ConnectivityRun
public import Papers.arxiv_2611_05981.RepairTransfer

/-!
# Executable connectivity with explicit randomness and integer parameters
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

open Finset

section

open LocalRepair ConnectEvents

variable {n k m t b T : ℕ}

/-- A run supplied with a tree search budget, block count, auxiliary draw and schedule.
The integer budget for the probability theorems is `cutoff k`. -/
@[expose] def execute (limit b : ℕ) (d a : FormulaDraw n k m) (σ τ : Assignment n)
    (us : Schedule n t) : Option (List (Fin n)) :=
  connect (ruleWith limit) b d a σ τ us

/-- Every successful return is sound even if the user chooses a different tree budget. -/
theorem execute_correct {d a : FormulaDraw n k m} {σ τ : Assignment n}
    {us : Schedule n (T * n)} {limit : ℕ} {w : List (Fin n)}
    (h : execute limit b d a σ τ us = some w) :
    SatisfyingPath (drawFormula d) univ σ τ w ∧ w.length ≤ budget n m T b :=
  run_correct h

/-- The probability in the statements of Theorem 1.1 is exactly that of the
executable function on independent input tapes. -/
theorem runProbability_execute (hkn : k ≤ n) (b t : ℕ) (d : FormulaDraw n k m)
    (σ τ : Assignment n) :
    runProbability hkn (rule k) b t d σ τ =
      ∑ a, drawMass hkn a * scheduleRate (fun us : Schedule n t ↦
        (execute (cutoff k) b d a σ τ us).isSome) := rfl

end

end

end Papers.arxiv_2611_05981.Connectivity
