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

public import Papers.arxiv_2611_05981.RepairFull
import Mathlib.Tactic.Linarith

/-!
# Connectivity from escape at a width-dependent tolerance

The allowance for roots that fail the tree condition enters the regular set
and the short-displacement event. Any positive allowance suffices to choose
the degree cutoff before fixing the walk length, uniformly in the density.
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

open Filter Finset Augmentation ConnectEvents Spread LocalRepair

variable {n k m b T D : ℕ}

open scoped Classical in
private theorem bounds_of_escape (hk : 16 ≤ k) (hkn : k ≤ n) (hm : m + m ≤ 2 ^ k * n)
    (hb : blockCount (scale k) (repairScale k) T ≤ b) (hn : b ≤ n) {η : ℝ}
    (ht : (∑ d : FormulaDraw n k (m + m) with
        ¬LocalTreeStructure (drawFormula d) k D η, drawMass hkn d) ≤ 1 / (2 * (n : ℝ) ^ 4))
    (he : ∀ z, poissonMass (clauseWeight hkn) (shortRate (T * n) k D (repairScale k) η z) m ≤
      Real.exp (-4 * repairScale k ^ 10 * n))
    {R : RepairRule n k} (hr : ∀ z, poissonMass (clauseWeight hkn)
      (repairFailureRate (T * n) (repairScale k) (regularSet n k D (repairScale k) η) R z) m ≤
      Real.exp (-(repairScale k ^ 8) * n)) :
    (walkEvents b (T * n) (repairScale k) (regularSet n k D (repairScale k) η) R).Bounds
      hkn m (repairScale k) := by
  obtain ⟨hρ, hρk, hρ'⟩ := repairScale_bounds (k := k) (by omega)
  have hs : repairScale k ^ 2 * n / 8 ≤ (n : ℝ) / 4 := by
    have hsq := pow_le_one₀ hρ.le hρ'.le (n := 2)
    linarith only [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg n), Nat.cast_nonneg (α := ℝ) n]
  refine bounds_of_fixed_start hkn _ R ?_ ?_ ?_ hr
  · refine original_regularity hk hkn hm _ ?_ ht
    simp only [walkEvents, repairScale, ite_eq_left (show 2 ≤ k by omega)]
  · exact original_proximity hkn (scale_pos (by omega)) hρ T hb hn _ rfl
      (fun B ↦ exploration_tail (by omega) hkn hm hs B (T * n))
  · exact fun z ↦ exceptionRate_of_escape hk hkn (by omega) hρ hρk z (he z)

open scoped Classical in
/-- Algorithm 2 with the verified repair rule, conditional only on escape
for positive clause counts at any eventually positive tree tolerance. -/
theorem eventual_run_of_escape {γ : ℝ} (hγ : γ ≤ 1) (η : ℕ → ℝ)
    (hη : ∀ᶠ k in atTop, 0 < η k) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ D : ℕ in atTop, ∀ T : ℕ, ∃ b : ℕ, 0 < b ∧
      ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ, (m : ℝ) / n ≤ connectivityDensity k γ →
        (1 ≤ m → ∀ z, poissonMass (clauseWeight hkn)
          (shortRate (T * n) k D (repairScale k) (η k) z) m ≤
            Real.exp (-4 * repairScale k ^ 10 * n)) →
        1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
          Typical (drawFormula d) (runProbability hkn (rule k) b (T * n) d) (budget n m T b),
          drawMass hkn d := by
  filter_upwards [eventual_density hγ, eventual_connectBound, eventually_ge_atTop 16,
    Weighted.eventual_centralScale, eventual_repair, hη] with k hd herr hk hs hr hη'
  obtain ⟨hρ, _, hρ'⟩ := repairScale_bounds (k := k) (by omega)
  filter_upwards [eventual_tree_failure (k := k) (by omega) hη'] with D htree
  intro T
  let b := blockCount (scale k) (repairScale k) T
  have hb : 0 < b := blockCount_pos (scale_pos (by omega)) hρ T
  refine ⟨b, hb, ?_⟩
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop b, herr b hb, htree,
    eventually_ge_atTop (32 * k), eventually_ge_atTop 4096000, hr] with n hkn hn he ht hn32 hn4 hr'
  refine ⟨hkn, ?_⟩
  intro m hα hesc
  by_cases hm : m = 0
  · subst m
    have hempty (d : FormulaDraw n k 0) :
        runProbability hkn (rule k) b (T * n) d = fun _ _ ↦ 1 :=
      funext fun σ ↦ funext fun τ ↦ runProbability_empty (by omega) hkn _ _ _ d σ τ
    simp only [hempty, budget, ↓reduceIte, typical_empty_probability (show 0 < n by omega)]
    exact sub_le_self _ (by positivity)
  have hm' := Nat.one_le_iff_ne_zero.mpr hm
  have hov := Weighted.connectivity_overlap hk hkn hn32 hn4 hs (hα.trans hd.1)
  have hm2 := double_draw_size (by omega) (hα.trans hd.1)
  have hbk := bounds_of_escape hk hkn hm2 (b := b) (T := T) le_rfl hn (ht hkn _ hm2)
    (hesc hm') (R := rule k) (fun z ↦ hr' hkn m (hα.trans hd.2.1) z (T * n) D (η k))
  have herror : connectBound n k m b (repairScale k) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    rw [repairScale, ite_eq_left (show 2 ≤ k by omega)]
    exact he m (by omega)
  have hprob := typical_of_walk_bounds (by omega) hkn hm' (hα.trans hd.1) hb hρ hρ'
    _ _ hbk (Weighted.cutoff_of_overlap hk hkn hov) herror
  rw [budget, ite_eq_right hm, add_mul, mul_assoc]
  refine hprob.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ ↦ (drawMass_pos hkn d).le))
  intro d hd
  obtain ⟨hd, hg⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hd, hg.mono fun _ hσ _ hτ ↦
    good_prob_le_run_prob hm' hkn hb hρ hρ' _ _ hσ hτ⟩

end

end Papers.arxiv_2611_05981.Connectivity
