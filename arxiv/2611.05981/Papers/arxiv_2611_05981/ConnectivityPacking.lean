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
public import Papers.arxiv_2611_05981.RepairMean

/-!
# The full connectivity range conditional on two static estimates
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

open Finset

noncomputable section

open Filter Augmentation ConnectEvents Escape LocalRepair

open scoped Classical in
/-- Reduction of the success and component conclusions to two estimates on a
single Poisson formula. No algorithmic failure event is an input. -/
theorem eventual_run_of_packing {γ : ℝ} (hγ : γ ≤ 1) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ D : ℕ in atTop, ∀ᶠ T : ℕ in atTop, ∃ b : ℕ, 0 < b ∧
      ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ, (m : ℝ) / n ≤ connectivityDensity k γ →
        (1 ≤ m → FlowInput hkn m D ∧ PackingBound hkn m) →
        1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
          Typical (drawFormula d) (runProbability hkn (rule k) b (T * n) d) (budget n m T b),
          drawMass hkn d := by
  filter_upwards [eventual_run_of_flow hγ, eventual_repair_of_packing] with k hr hp
  filter_upwards [hr] with D hD
  filter_upwards [hD] with T hT
  obtain ⟨b, hb, hn⟩ := hT
  refine ⟨b, hb, ?_⟩
  filter_upwards [hn, hp] with n ht hg
  obtain ⟨hkn, hw⟩ := ht
  refine ⟨hkn, ?_⟩
  intro m hm hi
  apply hw m hm (rule k)
  intro h
  obtain ⟨hf, hs⟩ := hi h
  exact ⟨hf, fun hd z ↦ hg hkn m hd hs z (T * n) D (treeTolerance k)⟩

end

end

end Papers.arxiv_2611_05981.Connectivity
