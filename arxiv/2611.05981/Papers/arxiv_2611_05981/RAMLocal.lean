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

public import Papers.arxiv_2611_05981.RAMPath
public import Papers.arxiv_2611_05981.LocalReversal
import Mathlib.Tactic.Linarith

/-!
# Both algorithmic conclusions below rigidity
-/

namespace Papers.arxiv_2611_05981.RepairRAM

public section

noncomputable section

open Finset LocalRepair

open Filter LocalTime Connectivity Obstruction

variable {k n m : ℕ} {p : Time.Program} {d : FormulaDraw n k m}

/-- Every solution in the radius is handled by the measured evaluator. -/
@[expose] def Nearby (k : ℕ) (F : Formula n m) (x : Assignment n) :=
  ∀ y, Satisfies F univ y → (hammingDist x y : ℝ) ≤ repairScale k ^ 2 / 2 * n →
    ∃ w, (path k (cutoff k) F x y).1 = some w ∧ SatisfyingPath F univ x y w ∧
      (w.length : ℝ) ≤ repairScale k * n

/-- Both conclusions apply to the very same set of solutions. -/
@[expose] def Both (p : Time.Program) (d : FormulaDraw n k m) :=
  (drawSolutions d).Nonempty ∧ ∃ A ⊆ drawSolutions d,
    (1 - 1 / (n : ℝ)) * (drawSolutions d).card ≤ A.card ∧
      ∀ x ∈ A, Reversal p k (drawFormula d) x ∧ Nearby k (drawFormula d) x

theorem both_of_success (he : Success p d) : Both p d := by
  obtain ⟨hs, A, ha, hc, hh⟩ := he
  refine ⟨hs, A, ha, hc, fun x hx ↦ ⟨(hh x hx).1, fun y hy hd ↦ ?_⟩⟩
  have hw : ∀ j, ((drawFormula d) j).vars.card ≤ k :=
    fun j ↦ (mem_powersetCard.mp (d j).1.property).2.le
  rw [path_eq hw]
  exact (hh x hx).2 y hy (by linarith only [hd])

open scoped Classical in
/-- Theorem 1.3(a,b). At fixed width the two time constants, the program
and the positive radius coefficient are independent of the dimensions. -/
theorem local_connectivity :
    ∀ᶠ k : ℕ in atTop, 0 < repairScale k ^ 2 / 2 ∧ repairScale k < 1 ∧
      ∃ (p : Time.Program) (C D : ℕ), ∀ᶠ n : ℕ in atTop, ∃ h : k ≤ n,
        Linear p k (cutoff k) C n ∧ Quadratic k (cutoff k) D n ∧
        ∀ m : ℕ, (m : ℝ) / n ≤ loosenessLower k → m ≤ 2 ^ k * n ∧
          1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with Both p d, drawMass h d := by
  filter_upwards [eventual_scale, looseness] with k hs he
  have hk := hs.hk
  obtain ⟨hp, _, hl⟩ := repairScale_bounds hk
  obtain ⟨p, C, ht⟩ := he
  refine ⟨by positivity, hl, p, C, pathFactor k (cutoff k) * (1 + 2 ^ k), ?_⟩
  filter_upwards [ht, eventually_gt_atTop 0] with n ht' hn
  obtain ⟨h, hv, hu⟩ := ht'
  refine ⟨h, hv, quadratic k hn, fun m hm ↦
    ⟨capacity hs.toLarge hn (hm.trans (loosenessLower_le hk)), (hu m hm).trans ?_⟩⟩
  exact sum_le_sum_of_subset_of_nonneg
    (fun d hd ↦ mem_filter.mpr ⟨mem_univ _, both_of_success (mem_filter.mp hd).2⟩)
    fun d _ _ ↦ (drawMass_pos _ _).le

end

end

end Papers.arxiv_2611_05981.RepairRAM
