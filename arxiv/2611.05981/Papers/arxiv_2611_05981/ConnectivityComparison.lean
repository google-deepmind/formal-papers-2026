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

public import Papers.arxiv_2611_05981.ConnectivityPacking
public import Papers.arxiv_2611_05981.RepairLocalLimit
public import Papers.arxiv_2611_05981.RepairDistancePacking

/-!
# The remaining local inputs for connectivity and local paths
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

open Finset

noncomputable section

open Filter Augmentation ConnectEvents Escape LocalRepair

open scoped Classical in
/-- A comparison of the forward exploration at one root suffices on the repair
side. The flow input concerns marked local updates on the planted formula. -/
theorem eventual_run_of_comparison {γ : ℝ} (hγ : γ ≤ 1) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ D : ℕ in atTop, ∀ᶠ T : ℕ in atTop, ∃ b : ℕ, 0 < b ∧
      ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ, (m : ℝ) / n ≤ connectivityDensity k γ →
        (1 ≤ m → FlowInput hkn m D ∧ ForwardComparison hkn m) →
        1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
          Typical (drawFormula d) (runProbability hkn (rule k) b (T * n) d) (budget n m T b),
          drawMass hkn d := by
  filter_upwards [eventual_run_of_packing hγ, eventual_packing_of_comparison,
    eventual_density hγ] with k hr hp hd
  filter_upwards [hr] with D hD
  filter_upwards [hD] with T hT
  obtain ⟨b, hb, hn⟩ := hT
  refine ⟨b, hb, ?_⟩
  filter_upwards [hn, hp] with n ht hg
  obtain ⟨hkn, hw⟩ := ht
  refine ⟨hkn, ?_⟩
  intro m hm hi
  exact hw m hm (fun h ↦ ⟨(hi h).1, hg hkn m (hm.trans hd.2.1) (hi h).2⟩)

/-- Lemma 7.13 only needs the forward exploration comparison. -/
theorem eventual_local_of_comparison :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ,
      (m : ℝ) / n ≤ repairDensity k → ForwardComparison hkn m →
        LocalLaw hkn m (repairScale k) := by
  filter_upwards [eventual_local_of_packing, eventual_packing_of_comparison] with k h p
  filter_upwards [h, p] with n hn pn
  obtain ⟨hkn, hw⟩ := hn
  exact ⟨hkn, fun m hm ht ↦ hw m hm (pn hkn m hm ht)⟩

end

end

end Papers.arxiv_2611_05981.Connectivity
