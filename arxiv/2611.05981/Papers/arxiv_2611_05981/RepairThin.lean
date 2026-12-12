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

public import Papers.arxiv_2611_05981.RepairFailure
public import Papers.arxiv_2611_05981.RepairTreeView

/-!
# Repairs from a supply of roots outside every small set
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

noncomputable section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

open Filter Augmentation ConnectEvents Spread Escape Connectivity

/-- Too many clauses without a singleton tree available outside an avoided set. -/
@[expose] def scarceSingletons (ρ : ℝ) (z : Assignment n) (S : Multiset (RandomClause n k)) :=
  ∃ B : Finset (Fin n), (B.card : ℝ) ≤ ρ * n ∧
    max (ρ ^ 4 * n) (B.card / (1024 * Real.log k ^ 20)) ≤ (singletonBlocked z B S : ℝ)

theorem covers_singletons (hl : 1 ≤ Real.log k ^ 6) (ρ : ℝ) (z : Assignment n) :
    CoversBlocked ρ z (k := k) (scarceSingletons ρ z) := by
  intro S y he B hb
  exact lt_of_le_of_lt (Nat.cast_le.mpr (view_noTree hl z z y S B))
    (lt_of_not_ge fun ht ↦ he ⟨B, hb, ht⟩)

/-- If a small fraction of variables is free, testing singleton trees already suffices.
The cutoff is allowed to tend to zero with the width. -/
theorem eventual_thin :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (hkn : k ≤ n) (m : ℕ), m ≤ 2 ^ k * n →
      ∀ z : Assignment n, poissonMass (clauseWeight hkn) (fun S ↦
        if (1 - Real.log k ^ 32 / (2 * k)) * n < ((forcedVars z S).card : ℝ)
        then 1 else 0) m ≤ Real.exp (-10 * repairScale k ^ 8 * n) →
      risk hkn m (scarceSingletons (repairScale k) z) ≤
        2 * Real.exp (-10 * repairScale k ^ 8 * n) := by
  classical
  filter_upwards [eventual_thin_rate, eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
    with k hr hk hl
  change 2 ≤ Real.log k at hl
  intro n hkn m hm z h
  have hn : 0 < n := by omega
  have hs : repairScale k ≤ Real.log k ^ 32 / (8 * k) := by
    refine (repairScale_bounds hk).2.1.trans ?_
    have hu : (8 : ℝ) ≤ Real.log k ^ 32 :=
      le_trans (by norm_num : (8 : ℝ) ≤ 2 ^ 32) (pow_le_pow_left₀ (by norm_num) hl _)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  have ht := blocked_of_stable hkn hk z (fun _ ↦ forcedVars z) (forcedVars_stable z)
    (p := Real.exp (-(Real.log k ^ 32) / (4 * k)) ^ k / 2 ^ k) (by positivity)
    (fun B A hB ↦ thinMark_mass hn hkn z B A (hB.trans
      (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)))) (fun b r ↦ hr n m b r hn hm)
  rw [risk_eq, two_mul]
  refine le_trans ?_ (add_le_add h ht)
  apply poisson_two_events
  rintro S ⟨B, hb, hx⟩
  exact or_iff_not_imp_left.mpr fun hh ↦ ⟨B, hb, le_of_not_gt hh, hx⟩

/-- The exceptional event needed from Lemma 3.3. It involves only the clauses
of the initial draw, with no walk or repair procedure. -/
@[expose] def scarceTrees (ρ : ℝ) (z : Assignment n) (S : Multiset (RandomClause n k)) :=
  ∃ B : Finset (Fin n), (B.card : ℝ) ≤ ρ * n ∧
    (n : ℝ) / 2 < ((unavailable z B S).card : ℝ)

/-- The simultaneous deletion estimate for roots with complete trees. -/
@[expose] def excessBlocked (ρ : ℝ) (z : Assignment n) (S : Multiset (RandomClause n k)) :=
  ∃ B : Finset (Fin n), (B.card : ℝ) ≤ ρ * n ∧
    ((unavailable z B S).card : ℝ) ≤ (n : ℝ) / 2 ∧
    max (ρ ^ 4 * n) (B.card / (1024 * Real.log k ^ 20)) ≤
      (S.countP (blockedMark z B (unavailable z B S)) : ℝ)

theorem covers_trees (ρ : ℝ) (z : Assignment n) :
    CoversBlocked ρ z (k := k) (fun S ↦ scarceTrees ρ z S ∨ excessBlocked ρ z S) := by
  intro S y he B hb
  refine lt_of_le_of_lt (Nat.cast_le.mpr (view_noTree_le z z y S B)) (lt_of_not_ge ?_)
  intro h
  have ha := le_of_not_gt fun ht ↦ he (.inl ⟨B, hb, ht⟩)
  exact he (.inr ⟨B, hb, ha, h⟩)

theorem eventual_repair_of_trees :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ repairDensity k → m ≤ 2 ^ k * n →
      ∀ z : Assignment n, risk hkn m (scarceTrees (repairScale k) z) ≤
        Real.exp (-10 * repairScale k ^ 8 * n) →
      ∀ t D, ∀ η : ℝ, poissonMass (clauseWeight hkn)
        (repairFailureRate t (repairScale k) (regularSet n k D (repairScale k) η) (rule k) z) m ≤
          Real.exp (-(repairScale k ^ 8) * n) := by
  classical
  filter_upwards [eventual_failure_of_blocked, eventual_blocked_of_stable] with k hf hs
  filter_upwards [hf] with n hf'
  intro hkn m hm hu z he
  apply hf' hkn m hm hu z _ (covers_trees _ z)
  rw [two_mul]
  refine (risk_union hkn m _ _).trans (add_le_add he ?_)
  unfold excessBlocked
  rw [risk_eq]
  exact hs n hkn m hu z (unavailable z) (unavailable_stable z)

end

end

end Papers.arxiv_2611_05981.LocalRepair
