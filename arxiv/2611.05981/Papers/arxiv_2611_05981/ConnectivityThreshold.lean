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

public import Papers.arxiv_2611_05981.ConnectivityTolerance
public import Papers.arxiv_2611_05981.EscapeThreshold
public import Papers.arxiv_2611_05981.EscapeTolerance

/-!
# Connectivity from a sharper entropy estimate
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

noncomputable section

open Finset Filter Augmentation ConnectEvents Escape LocalRepair SoftField

open scoped Classical in
/-- At the full endpoint, only densities above the unforced-root range
require more general local updates. Their expected flow need only be
four times the tolerance given by the Hamming ball estimate. -/
theorem eventual_endpoint_of_entropy_flow :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ D : ℕ in atTop,
      ∃ T b C : ℕ, 0 < T ∧ 0 < b ∧ RunBounds k T b C ∧
        ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ, (m : ℝ) / n ≤ endpoint k →
          (entropyDensity k < (m : ℝ) / n → FlowAt hkn m D (entropyTolerance k)) →
          1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
            Typical (drawFormula d) (success hkn b T d) (budget n m T b), drawMass hkn d := by
  have hη := eventual_entropy.mono fun _ h ↦ h.1
  filter_upwards [eventual_run_of_escape gammaStar_bounds.2 entropyTolerance hη,
    eventual_entropy, eventual_entropy_lower, eventual_escape_at,
    eventual_density gammaStar_bounds.2, eventually_ge_atTop 2] with k hr he hl hs hd hk
  obtain ⟨hp, hi, hρ, hball, _⟩ := he
  filter_upwards [hr] with D hD
  obtain ⟨T, ht, hw⟩ := ((eventually_gt_atTop 0).and (hs _ hp hi hρ hball D)).exists
  obtain ⟨b, hb, hrun⟩ := hD T
  obtain ⟨C, hc⟩ := runBounds k T b hb
  refine ⟨T, b, C, ht, hb, hc, ?_⟩
  filter_upwards [hw, hrun] with n ht' hn
  obtain ⟨hkn, h⟩ := hn
  refine ⟨hkn, ?_⟩
  intro m hm hf
  simp only [success_eq]
  apply h m hm
  intro _
  have hm' : m ≤ 2 ^ k * n := le_trans (Nat.le_add_right m m)
    (double_draw_size (by omega) (hm.trans hd.1))
  refine ht' hkn m hm' ?_ (T * n) le_rfl
  rcases le_or_gt ((m : ℝ) / n) (entropyDensity k) with hu | hu
  · exact unforced_flow_at hk hkn D (hl n hkn m hu)
  · exact hf hu

open scoped Classical in
/-- Unconditional success and scan bounds up to
`2^k / k * (log k - 8 log log k - log 32768)`. -/
theorem eventual_entropy_run :
    ∀ᶠ k : ℕ in atTop, ∃ T b C : ℕ, 0 < T ∧ 0 < b ∧ RunBounds k T b C ∧
      ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ, (m : ℝ) / n ≤ entropyDensity k →
        1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
          Typical (drawFormula d) (success hkn b T d) (budget n m T b), drawMass hkn d := by
  filter_upwards [eventual_endpoint_of_entropy_flow, eventual_entropy_lt_endpoint] with k hr hd
  obtain ⟨_, T, b, C, ht, hb, hc, hn⟩ := hr.exists
  refine ⟨T, b, C, ht, hb, hc, ?_⟩
  filter_upwards [hn] with n hw
  obtain ⟨hkn, h⟩ := hw
  exact ⟨hkn, fun m hm ↦ h m (hm.trans hd.le) (fun hlt ↦ False.elim (hm.not_gt hlt))⟩

end

end

end Papers.arxiv_2611_05981.Connectivity
