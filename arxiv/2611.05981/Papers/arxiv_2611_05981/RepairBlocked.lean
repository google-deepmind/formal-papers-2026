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

public import Papers.arxiv_2611_05981.RepairBlockedCount
public import Papers.arxiv_2611_05981.RepairBlockedDeletion
public import Papers.arxiv_2611_05981.RepairBlockedForced
public import Papers.arxiv_2611_05981.RepairBlockedRate
public import Papers.arxiv_2611_05981.RepairForcing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Simultaneous bound for Lemma 7.11(i)

The deletion estimate gives a union bound over every avoided variable set,
provided each draw has sufficiently many available roots. No conditioning
on the existence of these roots is used. In the isolated-root range the
unforced variables alone supply enough singleton trees.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Filter Finset Augmentation Connectivity Escape

/-- Union bound parametrized by a cutoff for the number of forbidden roots
and a one-clause estimate valid up to that cutoff. -/
theorem blocked_of_stable {n k m : ℕ} (hkn : k ≤ n) (h2 : 2 ≤ k)
    (z : Assignment n) (D : Finset (Fin n) → Multiset (RandomClause n k) → Finset (Fin n))
    (hd : ∀ B, StableRoots z B (D B)) {u p : ℝ} (hp : 0 ≤ p)
    (hmass : ∀ B A : Finset (Fin n), (B.card : ℝ) ≤ repairScale k * n →
      (A.card : ℝ) ≤ u → (∑ c, if blockedMark z B A c then clauseWeight hkn c else 0) ≤ p)
    (hrate : ∀ b r : ℕ,
      max (repairScale k ^ 4 * n) (b / (1024 * Real.log k ^ 20)) ≤ (r : ℝ) →
      ((m : ℝ) * p) ^ r / r.factorial ≤
        Real.exp (-11 * (repairScale k ^ 4 * n)) * (repairScale k ^ 4) ^ b) :
        poissonMass (clauseWeight hkn) (fun S ↦ if ∃ B : Finset (Fin n),
          (B.card : ℝ) ≤ repairScale k * n ∧ ((D B S).card : ℝ) ≤ u ∧
            max (repairScale k ^ 4 * n) (B.card / (1024 * Real.log k ^ 20)) ≤
              (S.countP (blockedMark z B (D B S)) : ℝ)
          then 1 else 0) m ≤ Real.exp (-10 * repairScale k ^ 8 * n) := by
  let U := (univ : Finset (Fin n)).powerset.filter fun B ↦ (B.card : ℝ) ≤ repairScale k * n
  let t (B : Finset (Fin n)) :=
    max (repairScale k ^ 4 * n) (B.card / (1024 * Real.log k ^ 20))
  let E (B : Finset (Fin n)) (S : Multiset (RandomClause n k)) :=
    ((D B S).card : ℝ) ≤ u ∧ ⌈t B⌉₊ ≤ S.countP (blockedMark z B (D B S))
  let H (S : Multiset (RandomClause n k)) := ∃ B : Finset (Fin n),
    (B.card : ℝ) ≤ repairScale k * n ∧ ((D B S).card : ℝ) ≤ u ∧
      t B ≤ (S.countP (blockedMark z B (D B S)) : ℝ)
  refine (poisson_union (fun c ↦ (clauseWeight_pos hkn c).le) (sum_clauseWeight hkn) m U
    E H ?_).trans ?_
  · rintro S ⟨B, hb, ha, hv⟩
    exact ⟨B, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ B), hb⟩, ha, Nat.ceil_le.mpr hv⟩
  refine (sum_le_sum (g := fun B : Finset (Fin n) ↦
    Real.exp (-11 * (repairScale k ^ 4 * n)) * (repairScale k ^ 4) ^ B.card) ?_).trans
      (le_trans ?_ (repair_sum_sets h2 n))
  · intro B hB
    refine (blocked_tail hkn m (hd B) hp
      (fun A ↦ hmass B A (mem_filter.mp hB).2) ⌈t B⌉₊).trans ?_
    exact hrate B.card ⌈t B⌉₊ (Nat.le_ceil (t B))
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)

/-- Simultaneous estimate for every stable choice of forbidden roots.
The event includes the bound on the number of forbidden roots. -/
theorem eventual_blocked_of_stable :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (hkn : k ≤ n) (m : ℕ), m ≤ 2 ^ k * n →
      ∀ (z : Assignment n)
        (D : Finset (Fin n) → Multiset (RandomClause n k) → Finset (Fin n)),
      (∀ B, StableRoots z B (D B)) →
        poissonMass (clauseWeight hkn) (fun S ↦ if ∃ B : Finset (Fin n),
          (B.card : ℝ) ≤ repairScale k * n ∧ ((D B S).card : ℝ) ≤ (n : ℝ) / 2 ∧
            max (repairScale k ^ 4 * n) (B.card / (1024 * Real.log k ^ 20)) ≤
              (S.countP (blockedMark z B (D B S)) : ℝ)
          then 1 else 0) m ≤ Real.exp (-10 * repairScale k ^ 8 * n) := by
  filter_upwards [eventual_blocked_rate, eventually_ge_atTop 20] with k hrate hk
  intro n hkn m hm z D hd
  have hn : 0 < n := by omega
  have h2 : 2 ≤ k := by omega
  refine blocked_of_stable hkn h2 z D hd (p := (3 / 5) ^ k / 2 ^ k)
    (by positivity) ?_ (fun b r ↦ hrate n m b r hn hm)
  intro B A hB
  have hs : repairScale k ≤ 1 / 20 := (repairScale_bounds h2).2.1.trans
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk))
  have hb : (B.card : ℝ) ≤ (n : ℝ) / 20 := by
    linarith only [hB, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)]
  exact blockedMark_mass hn hkn z B A hb

/-- Union bound for two Poisson events, allowing an arbitrary covered event. -/
theorem poisson_two_events {n k : ℕ} (hkn : k ≤ n) (m : ℕ)
    (H E G : Multiset (RandomClause n k) → Prop) [DecidablePred H] [DecidablePred E]
    [DecidablePred G] (h : ∀ S, H S → E S ∨ G S) :
    poissonMass (clauseWeight hkn) (fun S ↦ if H S then 1 else 0) m ≤
      poissonMass (clauseWeight hkn) (fun S ↦ if E S then 1 else 0) m +
        poissonMass (clauseWeight hkn) (fun S ↦ if G S then 1 else 0) m := by
  let A : Bool → Multiset (RandomClause n k) → ℝ := fun b ↦
    if b then (fun S ↦ if E S then 1 else 0) else (fun S ↦ if G S then 1 else 0)
  have ha : ∀ b S, A b S ∈ Set.Icc (0 : ℝ) 1 := by
    intro b S
    cases b <;> simp [A] <;> split <;> simp
  have hu := poissonMass_union hkn m (F := fun S ↦ if H S then 1 else 0)
    (by intro S; split <;> simp) ha (fun S ↦ by
      simp only [A, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      split
      · next hh =>
        rcases h S hh with he | hg
        · rw [ite_eq_left he]
          split <;> norm_num
        · rw [ite_eq_left hg]
          split <;> norm_num
      · split <;> split <;> norm_num)
  rw [Fintype.sum_bool] at hu
  exact hu

/-- Lemma 7.11(i) in the isolated-root density range, using just the
unforced variables as available roots. -/
theorem eventual_singletonBlocked :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ isolatedDensity k → ∀ z,
        poissonMass (clauseWeight hkn) (fun S ↦ if ∃ B : Finset (Fin n),
          (B.card : ℝ) ≤ repairScale k * n ∧
          max (repairScale k ^ 4 * n) (B.card / (1024 * Real.log k ^ 20)) ≤
            (singletonBlocked z B S : ℝ)
          then 1 else 0) m ≤ 2 * Real.exp (-10 * repairScale k ^ 8 * n) := by
  filter_upwards [eventual_blocked_of_stable, eventually_ge_atTop 40] with k hstable hk
  filter_upwards with n
  intro hkn m hm z
  let H (S : Multiset (RandomClause n k)) := ∃ B : Finset (Fin n),
    (B.card : ℝ) ≤ repairScale k * n ∧
    max (repairScale k ^ 4 * n) (B.card / (1024 * Real.log k ^ 20)) ≤ (singletonBlocked z B S : ℝ)
  let E (S : Multiset (RandomClause n k)) := (n : ℝ) / 2 < (forcedVars z S).card
  let G (S : Multiset (RandomClause n k)) := ∃ B : Finset (Fin n),
    (B.card : ℝ) ≤ repairScale k * n ∧
    ((forcedVars z S).card : ℝ) ≤ (n : ℝ) / 2 ∧
    max (repairScale k ^ 4 * n) (B.card / (1024 * Real.log k ^ 20)) ≤ (singletonBlocked z B S : ℝ)
  rw [two_mul]
  refine (poisson_two_events hkn m H E G ?_).trans
    (add_le_add (forcedVars_tail hk hkn hm z) ?_)
  · rintro S ⟨B, hb, ht⟩
    exact or_iff_not_imp_left.mpr fun he ↦ ⟨B, hb, le_of_not_gt he, ht⟩
  · exact hstable n hkn m (isolated_forcing_density (by omega) hkn hm).1 z
      (fun _ ↦ forcedVars z) (forcedVars_stable z)

end

end Papers.arxiv_2611_05981.LocalRepair
