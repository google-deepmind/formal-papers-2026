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

public import Papers.arxiv_2611_05981.LocalLinear
public import Papers.arxiv_2611_05981.LooseLaw

/-!
# Theorem 1.3(a) with a worst-case linear clock
-/

namespace Papers.arxiv_2611_05981.LocalTime

public section

noncomputable section

open Finset Time Looseness

open Connectivity LocalRepair Obstruction Filter Real

variable {k n m C : ℕ} {p : Program} {d : FormulaDraw n k m}

/-- The machine returns a coded satisfying path of the prescribed length. -/
@[expose] def Reversal (p : Program) (k : ℕ) (F : Formula n m) (x : Assignment n) :=
  ∀ v, ∃ w : List (Fin n), (machine p k F x v).value = code (some w) ∧
    (w.length : ℝ) ≤ 32 * log k ^ 5 * log n ∧
      ∃ y, SatisfyingPath F univ x y w ∧ y v ≠ x v

/-- The same solutions also admit short satisfying paths to all nearby solutions. -/
@[expose] def Success (p : Program) (d : FormulaDraw n k m) :=
  (drawSolutions d).Nonempty ∧ ∃ A ⊆ drawSolutions d,
    (1 - 1 / (n : ℝ)) * (drawSolutions d).card ≤ A.card ∧
      ∀ x ∈ A, Reversal p k (drawFormula d) x ∧
        LocalPaths (drawFormula d) k (repairScale k) x

theorem success_of_joint (h : Linear p k (cutoff k) C n) (hm : m ≤ 2 ^ k * n)
    (he : Joint d) : Success p d := by
  obtain ⟨hn, A, ha, hs, hu⟩ := he
  refine ⟨hn, A, ha, hs, fun x hx ↦ ⟨fun v ↦ ?_, (hu x hx).2⟩⟩
  obtain ⟨w, hw, hl, hy⟩ := (hu x hx).1 v
  have ht := (h m hm (drawFormula d)
    (fun c ↦ (mem_powersetCard.mp (d c).1.property).2.le) x v).1
  exact ⟨w, ht.trans (congrArg Time.code hw), hl, hy⟩

open scoped Classical in
/-- Theorem 1.3(a). The program and linear coefficient are chosen before n.
The probability conclusion includes the path assertion of part (b). -/
theorem looseness :
    ∀ᶠ k : ℕ in atTop, ∃ (p : Program) (C : ℕ), ∀ᶠ n : ℕ in atTop, ∃ h : k ≤ n,
      Linear p k (cutoff k) C n ∧ ∀ m : ℕ, (m : ℝ) / n ≤ loosenessLower k →
        1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with Success p d, drawMass h d := by
  filter_upwards [eventual_scale, looseness_paths] with k hk he
  obtain ⟨p, C, ht⟩ := linear hk.hk (cutoff k)
  refine ⟨p, C, ?_⟩
  filter_upwards [he, ht, eventually_gt_atTop 0] with n he' ht' hn
  obtain ⟨h, hh⟩ := he'
  refine ⟨h, ht', fun m hm ↦ (hh m hm).trans ?_⟩
  have hw := capacity hk.toLarge hn (hm.trans (loosenessLower_le hk.hk))
  exact sum_le_sum_of_subset_of_nonneg
    (fun d hd ↦ mem_filter.mpr ⟨mem_univ _, success_of_joint ht' hw (mem_filter.mp hd).2⟩)
    fun d _ _ ↦ (drawMass_pos _ _).le

end

end

end Papers.arxiv_2611_05981.LocalTime
