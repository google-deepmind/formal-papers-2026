/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.Sensitivity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Averaging over single deletions

The argument of section 3.2.2 compares two single deletions with their common
double deletion. Two disjoint families of the same size suffice when all
cross-family pairs have well-separated output laws.
-/

namespace Papers.arxiv_2609_32357

public section

open scoped BigOperators

/-- Two disjoint families of `k` deletions whose output laws are all at least `k` apart across
the two families give a single deletion with sensitivity at least `k² / (2 * E.card)`. -/
theorem exists_averageSensitivity_erase_ge_of_crossSeparation {V : Type} [Fintype V]
    [DecidableEq V] (A : Algorithm) (E : Finset (Constraint V)) {k : ℕ} (hk : 0 < k)
    (left right : Fin k ↪ Constraint V) (hleft : ∀ i, left i ∈ E)
    (hright : ∀ j, right j ∈ E) (hdisj : ∀ i j, left i ≠ right j)
    (hsep : ∀ i j, (k : ℝ) ≤ wasserstein (A (E.val.erase (left i)))
      (A (E.val.erase (right j)))) :
    ∃ c ∈ E, (k : ℝ) ^ 2 / (2 * E.card) ≤ averageSensitivity A (E.val.erase c) := by
  classical
  let z : Fin k := ⟨0, hk⟩
  let D (c d : Constraint V) : ℝ :=
    wasserstein (A (E.val.erase c)) (A ((E.val.erase c).erase d))
  have hE : (0 : ℝ) < E.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨left z, hleft z⟩
  have hcross (i j : Fin k) : (k : ℝ) ≤ D (left i) (right j) + D (right j) (left i) := by
    apply (hsep i j).trans
    simpa only [D, Multiset.erase_comm E.val (left i) (right j),
      wasserstein_comm (A (E.val.erase (right j)))] using
      wasserstein_triangle (A (E.val.erase (left i)))
        (A ((E.val.erase (right j)).erase (left i))) (A (E.val.erase (right j)))
  by_contra hnone
  have hsens (c : Constraint V) (hc : c ∈ E) :
      averageSensitivity A (E.val.erase c) < (k : ℝ) ^ 2 / (2 * E.card) :=
    lt_of_not_ge (fun h => hnone ⟨c, hc, h⟩)
  have hrow (c : Constraint V) (hc : c ∈ E) (p : Fin k ↪ Constraint V)
      (hp : ∀ i, p i ∈ E) (hne : ∀ i, p i ≠ c) :
      (∑ i, D c (p i)) < (k : ℝ) ^ 2 / 2 := by
    let J := E.erase c
    have hJ : J.Nonempty := ⟨p z, Finset.mem_erase.mpr ⟨hne z, hp z⟩⟩
    have hI : E.val.erase c ≠ 0 := by
      rw [← Finset.erase_val, ne_eq, Finset.val_eq_zero]
      exact hJ.ne_empty
    have hpos : (0 : ℝ) < (E.val.erase c).card := by
      rw [← Finset.erase_val]
      exact_mod_cast hJ.card_pos
    have hcard : ((E.val.erase c).card : ℝ) ≤ E.card := by
      rw [← Finset.erase_val]
      exact_mod_cast Finset.card_le_card (Finset.erase_subset c E)
    have hsum : (∑ d ∈ J, D c d) / ((E.val.erase c).card : ℝ) <
        (k : ℝ) ^ 2 / (2 * E.card) := by
      simpa only [averageSensitivity_eq_div A _ hI, J, Finset.sum_eq_multiset_sum,
        Finset.erase_val, D] using hsens c hc
    calc
      (∑ i, D c (p i)) = ∑ d ∈ Finset.univ.map p, D c d := by rw [Finset.sum_map]
      _ ≤ ∑ d ∈ J, D c d := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro d hd
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hd
          exact Finset.mem_erase.mpr ⟨hne i, hp i⟩
        · intro d _ _
          exact wasserstein_nonneg _ _
      _ < ((k : ℝ) ^ 2 / (2 * E.card)) * (E.val.erase c).card :=
        (div_lt_iff₀ hpos).mp hsum
      _ ≤ ((k : ℝ) ^ 2 / (2 * E.card)) * E.card :=
        mul_le_mul_of_nonneg_left hcard
          (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hE.le))
      _ = (k : ℝ) ^ 2 / 2 := by field_simp
  have huniv : (Finset.univ : Finset (Fin k)).Nonempty := ⟨z, Finset.mem_univ _⟩
  have hL : (∑ i : Fin k, ∑ j, D (left i) (right j)) < (k : ℝ) * ((k : ℝ) ^ 2 / 2) := by
    simpa using Finset.sum_lt_sum_of_nonempty huniv
      (fun i _ => hrow (left i) (hleft i) right hright (fun j => (hdisj i j).symm))
  have hR : (∑ j : Fin k, ∑ i, D (right j) (left i)) < (k : ℝ) * ((k : ℝ) ^ 2 / 2) := by
    simpa using Finset.sum_lt_sum_of_nonempty huniv
      (fun j _ => hrow (right j) (hright j) left hleft (fun i => hdisj i j))
  have htotal : (k : ℝ) ^ 3 ≤
      (∑ i : Fin k, ∑ j, D (left i) (right j)) +
        (∑ j : Fin k, ∑ i, D (right j) (left i)) := by
    calc
      (k : ℝ) ^ 3 = ∑ _i : Fin k, ∑ _j : Fin k, (k : ℝ) := by simp; ring
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, (D (left i) (right j) + D (right j) (left i)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcross i j
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
  linarith [add_lt_add hL hR]

end

end Papers.arxiv_2609_32357
