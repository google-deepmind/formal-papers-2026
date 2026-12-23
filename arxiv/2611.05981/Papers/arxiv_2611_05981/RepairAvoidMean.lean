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

public import Papers.arxiv_2611_05981.RepairAvoidRoot
import Mathlib.Tactic.Linarith

/-!
# Mean number of good roots in Lemma 3.3

A per-root lower bound for small trees and an average upper bound for
irregular neighborhoods suffice. Taking the union bound before summing
over the roots avoids requiring their independence.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation ConnectEvents Spread

variable {n k m r : ℕ}

open scoped Classical in
/-- Exact characterization of a successful root using the unfiltered draw. -/
theorem treeRoot_eq (r : ℕ) (z : Assignment n) (v : Fin n) (S : Multiset (RandomClause n k)) :
    treeRoot r z v S = if treeExists r z v S ∧ rootRisk r z v S = 0 then 1 else 0 := by
  simp only [treeRoot, treeExists, rootRisk, treeScore_eq, sampleAt_forcing,
    show sampleAt (indexed S) univ = S from bag_indexed _, Multiset.filter_filter]
  apply if_congr _ rfl rfl
  constructor
  · exact fun h ↦ ⟨h.2.extend, ite_eq_left h.1⟩
  · intro h
    refine ⟨?_, h.1.mono (Multiset.filter_le _ _)⟩
    by_contra hn
    exact one_ne_zero ((ite_eq_right hn).symm.trans h.2)

/-- Exchange a Poisson expectation with a finite sum of bounded observables. -/
theorem poisson_root_sum (hkn : k ≤ n) (m : ℕ)
    (g : Fin n → Multiset (RandomClause n k) → ℝ)
    (hg : ∀ v S, g v S ∈ Set.Icc (0 : ℝ) 1) :
    poissonMass (clauseWeight hkn) (fun S ↦ ∑ v, g v S) m =
      ∑ v, poissonMass (clauseWeight hkn) (g v) m := by
  have hfixed (j : ℕ) : fixedMass (clauseWeight hkn) (fun S ↦ ∑ v, g v S) j =
      ∑ v, fixedMass (clauseWeight hkn) (g v) j := by
    simp only [fixedMass, mul_sum]
    rw [sum_comm]
  unfold poissonMass
  simp only [hfixed, mul_sum]
  exact (hasSum_sum (s := univ) (fun v _ ↦
    (poissonMass_summable (fun c ↦ (clauseWeight_pos hkn c).le) (sum_clauseWeight hkn)
      (hg v) m).hasSum)).tsum_eq

theorem treeRoot_bound (hkn : k ≤ n) (m r : ℕ) (z : Assignment n) (v : Fin n) :
    risk hkn m (treeExists r z v) ≤
      poissonMass (clauseWeight hkn) (treeRoot r z v) m +
        poissonMass (clauseWeight hkn) (rootRisk r z v) m := by
  classical
  let G : Bool → Multiset (RandomClause n k) → ℝ :=
    fun b ↦ if b then treeRoot r z v else rootRisk r z v
  have hg (b : Bool) : ∀ S, G b S ∈ Set.Icc (0 : ℝ) 1 := by
    cases b
    exacts [rootRisk_mem _ _ _, treeRoot_mem _ _ _]
  rw [risk_eq]
  refine (poissonMass_union hkn m (by intro S; split <;> simp) hg ?_).trans_eq ?_
  · intro S
    simp only [G, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [treeRoot_eq]
    simp only [rootRisk]
    split_ifs <;> norm_num
    simp_all
  · simp [G]

/-- Per-root probability and averaged structural error yield the mean
needed for the concentration bound. -/
theorem mean_of_root (hkn : k ≤ n) (m r : ℕ) (z : Assignment n)
    (ht : ∀ v, 29 / 32 ≤ risk hkn m (treeExists r z v))
    (hr : poissonMass (clauseWeight hkn) (fun S ↦ ∑ v, rootRisk r z v S) m ≤ (n : ℝ) / 32) :
    7 * (n : ℝ) / 8 ≤ poissonMass (clauseWeight hkn) (treeTotal r z) m := by
  have he : treeTotal r z (k := k) = fun S ↦ ∑ v, treeRoot r z v S := rfl
  rw [he, poisson_root_sum hkn m _ (treeRoot_mem r z)]
  rw [poisson_root_sum hkn m _ (rootRisk_mem r z)] at hr
  have h := sum_le_sum (s := univ) fun v _ ↦ (ht v).trans (treeRoot_bound hkn m r z v)
  rw [sum_const, nsmul_eq_mul, card_fin, sum_add_distrib] at h
  linarith only [h, hr]

private theorem level_in_ball {F : Formula n m} {z : Assignment n}
    (T : ForcingTree F univ z) {u : Fin n} (hu : u ∈ T.vars) (hr : T.level u ≤ r) :
    u ∈ variableBall (coVariables F (forcing F univ z)) r T.root := by
  induction r generalizing u with
  | zero =>
    by_cases h : u = T.root
    · rw [h]
      exact root_mem_ball _ _ _
    obtain ⟨j, ⟨hj, rfl⟩, _⟩ := T.incoming u hu h
    rw [T.level_child j hj] at hr
    omega
  | succ r ih =>
    by_cases h : u = T.root
    · rw [h]
      exact root_mem_ball _ _ _
    obtain ⟨j, ⟨hj, rfl⟩, _⟩ := T.incoming u hu h
    rw [T.level_child j hj] at hr
    have hf : sat (F j) z = {T.parent j} := T.forces j hj
    have hp := (mem_sat.mp (show T.parent j ∈ sat (F j) z from hf.symm ▸
      mem_singleton_self _)).1
    have hj' : j ∈ forcing F univ z := mem_filter.mpr ⟨mem_univ _, by rw [hf, card_singleton]⟩
    exact ball_extend (ih (T.parent_mem j hj) (Nat.le_of_succ_le_succ hr))
      (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hj', hp⟩, T.incident j hj⟩)

/-- A small complete tree of bounded depth witnesses the geometric event
used by the mean estimate. -/
theorem treeExists_of_levels {S : Multiset (RandomClause n k)} {z : Assignment n}
    (T : ForcingTree (drawFormula (indexed S)) univ z) (hc : T.Complete)
    (hs : (T.vars.card : ℝ) ≤ Real.log k ^ 6) (hr : ∀ u ∈ T.vars, T.level u ≤ r) :
    treeExists r z T.root S :=
  ⟨T, rfl, hc, hs, fun u hu ↦ level_in_ball T hu (hr u hu)⟩

end

end Papers.arxiv_2611_05981.LocalRepair
