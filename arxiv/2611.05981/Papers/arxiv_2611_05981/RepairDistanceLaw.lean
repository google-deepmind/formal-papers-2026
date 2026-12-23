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

public import Papers.arxiv_2611_05981.RepairDistanceMean
public import Papers.arxiv_2611_05981.FormulaRegularity
public import Papers.arxiv_2611_05981.OverlapFull
import Mathlib.Tactic.Linarith

/-!
# Local connectivity of typical solutions

Both probability statements of Lemma 7.13 follow from a one-assignment
small-set estimate. The estimate is proved here throughout the unforced
density range. At larger densities the sole missing probabilistic input
in this reduction concerns the supply of roots with avoiding trees.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Filter Connectivity Escape

variable {n k m : ℕ} {ρ : ℝ}

open scoped Classical in
/-- The two probability conclusions of Lemma 7.13, with the algorithm
and the bound on its path length made explicit by `LocalTypical`. -/
@[expose] def LocalLaw (hkn : k ≤ n) (m : ℕ) (ρ : ℝ) : Prop :=
  (∑ d : FormulaDraw n k m with CountCut d ∧ ¬LocalTypical ρ d, drawMass hkn d) ≤
    1 / (n : ℝ) ^ 4 + Real.exp (-(ρ ^ 8 / 4) * n) ∧
  1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with LocalTypical ρ d, drawMass hkn d

open scoped Classical in
private theorem law_of_cutoff (hkn : k ≤ n) (hn : 0 < n)
    (hc : 1 - 1 / (2 * (n : ℝ)) ≤ ∑ d : FormulaDraw n k m with CountCut d, drawMass hkn d)
    (hb : (∑ d : FormulaDraw n k m with CountCut d ∧ ¬LocalTypical ρ d, drawMass hkn d) ≤
      1 / (n : ℝ) ^ 4 + Real.exp (-(ρ ^ 8 / 4) * n))
    (hr : 1 / (n : ℝ) ^ 4 + Real.exp (-(ρ ^ 8 / 4) * n) ≤ 1 / (2 * (n : ℝ))) :
    LocalLaw hkn m ρ := by
  refine ⟨hb, ?_⟩
  have hs : (∑ d : FormulaDraw n k m with CountCut d, drawMass hkn d) ≤
      (∑ d : FormulaDraw n k m with LocalTypical ρ d, drawMass hkn d) +
      (∑ d : FormulaDraw n k m with CountCut d ∧ ¬LocalTypical ρ d, drawMass hkn d) := by
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun d _ ↦ ?_
    by_cases ht : LocalTypical ρ d
    · by_cases hh : CountCut d
      · simp [hh, ht]
      · simpa [hh, ht] using (drawMass_pos hkn d).le
    · simp [ht]
  have he : 1 / (n : ℝ) = 2 * (1 / (2 * (n : ℝ))) := by field_simp
  linarith only [hs, he, hc, hb, hr]

/-- The local connectivity transfer from a uniform small-set error estimate. -/
theorem eventual_local_of_smallRisk :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ, m ≤ 2 ^ k * n →
      (m : ℝ) / n ≤ countDensity k →
      (∀ x, smallRisk hkn m (repairScale k) x ≤ 4 * Real.exp (-10 * repairScale k ^ 8 * n)) →
      LocalLaw hkn m (repairScale k) := by
  classical
  filter_upwards [eventual_distance_rate, eventual_sizeBounds, solution_count_lower,
    eventually_ge_atTop 16] with k hr hb hc hk
  obtain ⟨D, hd⟩ := (formula_regularity hk).exists
  have hk2 : 2 ≤ k := by omega
  filter_upwards [hr, hb, hc (fun _ ↦ 0) tendsto_const_nhds, hd,
    eventual_distance_errors (repairScale_bounds hk2).1] with n hrate hsize hcount hreg he
  obtain ⟨hkn, hcount⟩ := hcount
  refine ⟨hkn, ?_⟩
  intro m hm ha hsmall
  have hg : (∑ d : FormulaDraw n k m with
      ¬FormulaRegular (drawFormula d) k D (repairScale k) (treeTolerance k),
      drawMass hkn d) ≤ 1 / (n : ℝ) ^ 4 := by
    rw [repairScale, treeTolerance, ite_eq_left hk2, ite_eq_left hk2]
    exact hreg m hm (drawMass_independentUniformScopes hkn)
  have hmean := smallFailure_mean hsize hkn hsmall (hrate m hm)
  exact law_of_cutoff hkn hsize.hn (hcount m (by simpa using ha)).1
    (localTypical_cutoff hsize hkn hg hmean) he

/-- Reduction of the two bounds of Lemma 7.13 to the avoiding-tree estimate.
The original clause count is retained throughout, with no density inflation. -/
theorem eventual_local_of_trees :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ, m ≤ 2 ^ k * n →
      (m : ℝ) / n ≤ countDensity k → (m : ℝ) / n ≤ repairDensity k →
      (∀ x, risk hkn m (scarceTrees (repairScale k) x) ≤ Real.exp (-10 * repairScale k ^ 8 * n)) →
      LocalLaw hkn m (repairScale k) := by
  filter_upwards [eventual_local_of_smallRisk, eventual_smallRisk_of_blocked,
    eventual_blocked_of_stable] with k hc hs ht
  filter_upwards [hc, hs] with n hl hs'
  obtain ⟨hkn, h⟩ := hl
  refine ⟨hkn, ?_⟩
  intro m hm ha hr hp
  refine h m hm ha (fun x ↦ hs' hkn m hr hm x _ (covers_trees _ x) ?_)
  rw [two_mul]
  refine (risk_union hkn m _ _).trans (add_le_add (hp x) ?_)
  unfold excessBlocked
  rw [risk_eq]
  exact ht n hkn m hm x (unavailable x) (unavailable_stable x)

/-- Lemma 7.13 with explicit deterministic paths and both stated error
bounds at densities up to `2^k (log k - 10 log log k) / k`. -/
theorem eventual_local_unforced :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ,
      (m : ℝ) / n ≤ unforcedDensity k → LocalLaw hkn m (repairScale k) := by
  filter_upwards [eventual_local_of_smallRisk, eventual_smallRisk_unforced, unforced_density_le,
    eventual_density (γ := 1) le_rfl, eventual_sizeBounds] with k hl hs hd hd' hb
  filter_upwards [hl, hs, hb] with n hc hs' hn
  obtain ⟨hkn, h⟩ := hc
  refine ⟨hkn, ?_⟩
  intro m hm
  exact h m (unforced_size (by have := hn.hk; omega) hn.log_one hkn hm)
    (hm.trans (hd.trans hd'.2.2)) (hs' hkn m hm)

end

end Papers.arxiv_2611_05981.LocalRepair
