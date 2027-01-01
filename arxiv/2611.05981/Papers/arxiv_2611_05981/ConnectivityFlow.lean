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

public import Papers.arxiv_2611_05981.EscapeTail

/-!
# A reduction of Theorem 1.1 to local updates and repairs

Choose the degree cutoff first and the walk length second. Both are independent
of the number of variables and clauses. The local kernels and root score may
depend on the density. They enter only in the proof of the success probability.
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

open Filter Finset Augmentation ConnectEvents Escape

variable {n k : ℕ}

/-- The two remaining inputs for positive clause counts. The first involves
static local updates and the expected root score. The second is the failure
probability of the chosen repair procedure in Lemma 7.4. -/
structure FlowAndRepair (hkn : k ≤ n) (m T D : ℕ) (R : RepairRule n k) : Prop where
  flow : FlowInput hkn m D
  repairs : (m : ℝ) / n ≤ repairDensity k → ∀ z, poissonMass (clauseWeight hkn)
    (repairFailureRate (T * n) (repairScale k) (regular n k D) R z) m ≤
      Real.exp (-(repairScale k ^ 8) * n)

open scoped Classical in
/-- The success probability in Theorem 1.1 from local update data and a
repair estimate, including the zero-clause case without any hypotheses on
the repair procedure. -/
theorem eventual_run_of_flow {γ : ℝ} (hγ : γ ≤ 1) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ D : ℕ in atTop, ∀ᶠ T : ℕ in atTop, ∃ b : ℕ, 0 < b ∧
      ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ, (m : ℝ) / n ≤ connectivityDensity k γ →
        ∀ R : RepairRule n k, (1 ≤ m → FlowAndRepair hkn m T D R) →
          1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
            Typical (drawFormula d) (runProbability hkn R b (T * n) d) (budget n m T b),
            drawMass hkn d := by
  filter_upwards [eventual_connectivity_run hγ, eventual_escape_of_flow, eventual_density hγ]
    with k hr he hd
  filter_upwards [hr] with D hD
  filter_upwards [he D] with T hT
  obtain ⟨b, hb, hlarge⟩ := hD T
  refine ⟨b, hb, ?_⟩
  filter_upwards [hlarge, hT, eventually_ge_atTop 1] with n hn ht hn'
  obtain ⟨hkn, hw⟩ := hn
  refine ⟨hkn, ?_⟩
  intro m hm R hi
  apply hw m hm R
  intro hp
  have hm' : m ≤ 2 ^ k * n := le_trans (Nat.le_add_right m m)
    (double_draw_size hn' (hm.trans hd.1))
  exact ⟨ht hkn m hm' (hi hp).flow (T * n) le_rfl, (hi hp).repairs⟩

end

end Papers.arxiv_2611_05981.Connectivity
