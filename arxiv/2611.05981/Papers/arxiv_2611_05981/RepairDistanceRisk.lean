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

public import Papers.arxiv_2611_05981.ConnectivityUnforced
public import Papers.arxiv_2611_05981.RepairDistanceSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Single-solution transfer for Lemma 7.13

Use the two-endpoint Poisson comparison on the diagonal, where the extra
clauses can all be discarded. Its polynomial prefactor and small exponential
loss will be absorbed in the final estimate.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Filter Connectivity Augmentation ConnectEvents Escape

variable {n k m : ℕ} {ρ : ℝ}

open scoped Classical in
/-- Poisson probability of failure of the three estimates on the retained sample. -/
@[expose] noncomputable def smallRisk (hkn : k ≤ n) (m : ℕ) (ρ : ℝ) (x : Assignment n) : ℝ :=
  risk hkn m fun S ↦ ¬SmallSets (drawFormula (indexed S)) (kept S x) x k ρ

/-- Lemma 7.11 applied at a fixed assignment. Only the bound on the
blocked-tree event is left as an input. -/
theorem eventual_smallRisk_of_blocked :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ repairDensity k → m ≤ 2 ^ k * n →
      ∀ (z : Assignment n) (E : Multiset (RandomClause n k) → Prop),
      CoversBlocked (repairScale k) z E →
      risk hkn m E ≤ 2 * Real.exp (-10 * repairScale k ^ 8 * n) →
      smallRisk hkn m (repairScale k) z ≤ 4 * Real.exp (-10 * repairScale k ^ 8 * n) := by
  classical
  filter_upwards [eventual_forcing, eventual_signed_links] with k hf hl
  filter_upwards [hf, hl] with n hf' hl'
  intro hkn m hm hm' z E hc he
  let G (S : Multiset (RandomClause n k)) :=
    excessForcing (repairScale k) z S ∨ excessLinks (repairScale k) z S
  have hh : smallRisk hkn m (repairScale k) z ≤ risk hkn m E + risk hkn m G := by
    rw [smallRisk, risk_eq, risk_eq hkn m E, risk_eq hkn m G]
    apply poisson_two_events
    intro S hs
    by_contra h
    exact hs (small_of_view hc (by simpa only [view_self] using h))
  have hf'' : risk hkn m (excessForcing (repairScale k) z) ≤
      Real.exp (-10 * repairScale k ^ 8 * n) := by
    unfold excessForcing
    rw [risk_eq]
    exact hf' hkn m hm z
  have hl'' : risk hkn m (excessLinks (repairScale k) z) ≤
      Real.exp (-10 * repairScale k ^ 8 * n) := by
    rw [risk_eq]
    apply hl' hkn m hm' z
    rintro j d ⟨U, hu, hu', hv⟩
    exact ⟨U, hu, hu', by rwa [link_sum_bag] at hv⟩
  have hg := (risk_union hkn m _ _).trans (add_le_add hf'' hl'')
  exact (hh.trans (add_le_add he hg)).trans (by linarith)

theorem eventual_smallRisk_unforced :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ unforcedDensity k → ∀ z,
      smallRisk hkn m (repairScale k) z ≤ 4 * Real.exp (-10 * repairScale k ^ 8 * n) := by
  classical
  filter_upwards [eventual_smallRisk_of_blocked, eventual_star_packing,
    eventual_blocked_of_stable, unforced_density_le, eventual_density (γ := 1) le_rfl,
    ForcingDrift.eventually_large, eventually_ge_atTop 320] with k hf hs hb hd hd' hk hk'
  filter_upwards [hf, hs, eventually_gt_atTop 0] with n hf' hs' hn
  intro hkn m hm z
  have hu := hm.trans (hd.trans hd'.2.1)
  have hm' := capacity hk hn hu
  have ht := (hs' hkn m hm hu).trees hk' z
  apply hf' hkn m hu hm' z _ (covers_trees _ z)
  rw [two_mul]
  refine (risk_union hkn m _ _).trans (add_le_add ht ?_)
  unfold excessBlocked
  rw [risk_eq]
  exact hb n hkn m hm' z (unavailable z) (unavailable_stable z)

open scoped Classical in
/-- Indicator for failure of the three estimates on the original formula. -/
@[expose] noncomputable def smallFailure (ρ : ℝ) (d : FormulaDraw n k m)
    (x : Assignment n) : ℝ :=
  if ¬SmallSets (drawFormula d) univ x k ρ then 1 else 0

theorem smallFailure_mem (d : FormulaDraw n k m) (x : Assignment n) :
    smallFailure ρ d x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold smallFailure
  split <;> simp

/-- Conditional on a single fixed solution, the small-set failure probability
is controlled by the retained Poisson draw. -/
theorem smallFailure_cond (hk : 2 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m)
    (x : Assignment n) (ρ : ℝ) :
    (∑ d : FormulaDraw n k m with x ∈ drawSolutions d, drawMass hkn d * smallFailure ρ d x) /
      (∑ d : FormulaDraw n k m with x ∈ drawSolutions d, drawMass hkn d) ≤
      15 * Real.sqrt m * Real.exp (4 * m * ((2 : ℝ) ^ k)⁻¹ ^ 2) * smallRisk hkn m ρ x := by
  classical
  let f (S : Multiset (RandomClause n k)) : ℝ :=
    if ¬SmallSets (drawFormula (indexed S)) (kept S x) x k ρ then 1 else 0
  have hf (S) : f S ∈ Set.Icc (0 : ℝ) 1 := by unfold f; split <;> simp
  have h := poissonComparison hk hkn hm x x hf
  simp only [and_self] at h
  rw [smallRisk, risk_eq]
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum ?_)
    (sum_nonneg fun d _ ↦ (drawMass_pos hkn d).le)) h
  intro d hd
  refine mul_le_mul_of_nonneg_left ?_ (drawMass_pos hkn d).le
  unfold smallFailure
  split
  · next hs =>
    unfold auxiliaryRate
    have he (a : FormulaDraw n k m) : f (augmented x x d a) = 1 :=
      ite_eq_left fun hsmall ↦ hs (small_of_augmented d a (mem_filter.mp hd).2 hsmall)
    simp only [he, mul_one, sum_drawMass, le_refl]
  · exact (auxiliaryRate_mem hkn hf d x x).1

end

end Papers.arxiv_2611_05981.LocalRepair
