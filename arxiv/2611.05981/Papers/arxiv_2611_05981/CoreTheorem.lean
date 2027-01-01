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

public import Papers.arxiv_2611_05981.CoreComponent
import Mathlib.Tactic.Linarith

/-!
# Quantitative rigidity and geometric shattering
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift Filter
open scoped NNReal

variable {k n m : ℕ} {α : ℝ}
variable {d : FormulaDraw n k m} {x y : Assignment n} {R : Finset (Fin n)}

/-- Both conclusions in Theorem 5.1 hold on one event of the original formula. -/
@[expose] def Rigid (d : FormulaDraw n k m) :=
  (drawSolutions d).Nonempty ∧ TinyComponents d ∧
    ∃ A ⊆ drawSolutions d, (1 - error n k) * (drawSolutions d).card ≤ A.card ∧
      ∀ x ∈ A, Stable d x

theorem rigid_of_share (hk : Large k) (hn : 0 < n) (hc : (drawSolutions d).Nonempty)
    (hz : exp ((n : ℝ) / (2 * log k)) ≤ (drawSolutions d).card)
    (hs : share deficient d ≤ error n k) : Rigid d := by
  classical
  refine ⟨hc, all_components hk hn hz hs, (drawSolutions d).filter (fun x ↦ ¬deficient d x),
    filter_subset _ _, ?_, fun x hx ↦ stable_of_core hk hn (mem_filter.mp hx).2⟩
  have hh := (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hc))).mp hs
  have he := congrArg (Nat.cast : ℕ → ℝ)
    (card_filter_add_card_filter_not (s := drawSolutions d) (deficient d))
  rw [Nat.cast_add] at he
  linarith only [hh, he]

open scoped Classical in
/-- Theorem 5.1 with its sharper density window and the integer rounding of m. -/
theorem quantitative_rigidity :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∃ h : k ≤ n, ∀ (α : ℝ) (m : ℕ),
      sharp k ≤ α → α ≤ countDensity k → m = ⌊α * n⌋₊ →
      1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with Rigid d, drawMass h d := by
  filter_upwards [eventually_large, solution_count_lower, transfer_cost] with k hk hc ht
  filter_upwards [hc (fun _ ↦ 0) tendsto_const_nhds, ht, cost_decay hk, eventually_gt_atTop 0]
    with n he ht' hd hn
  obtain ⟨h, hu⟩ := he
  refine ⟨h, fun α m hl ha hm ↦ ?_⟩
  have hden := (floor_range hk h hl ha hm).2
  obtain ⟨hs, hz⟩ := hu m (by rwa [add_zero])
  exact typical h hn (by have := hk.hk; omega) deficient Rigid (exp_pos _)
    ((ht' h α m hl ha hm).trans hd) hs hz fun _ ↦ rigid_of_share hk hn

open scoped Classical in
/-- Theorem 1.3(c), retaining the component bound throughout this window. -/
theorem rigidity :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∃ h : k ≤ n, ∀ m : ℕ,
      rigidityDensity k ≤ (m : ℝ) / n → (m : ℝ) / n ≤ countDensity k →
      1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with Rigid d, drawMass h d := by
  filter_upwards [eventually_large, quantitative_rigidity] with k hk he
  filter_upwards [he, eventually_gt_atTop 0] with n ht hn
  obtain ⟨h, ha⟩ := ht
  refine ⟨h, fun m hl hu ↦ ha _ _ ((sharp_le hk).trans hl) hu ?_⟩
  rw [div_mul_cancel₀ _ (by positivity), Nat.floor_natCast]

end

end

end Papers.arxiv_2611_05981.CoreLaw
