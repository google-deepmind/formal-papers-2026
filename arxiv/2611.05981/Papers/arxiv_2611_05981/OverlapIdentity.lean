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

public import Papers.arxiv_2611_05981.OverlapBasic
public import Papers.arxiv_2611_05981.WeightedOverlap
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Overlap identity for the weighted count

In Appendix A the surviving Walsh terms contain only agreement signs.
Group them by their degree and count the scopes containing each fixed subset
of variables. This gives the without-replacement averages in the overlap formula.
-/

namespace Papers.arxiv_2611_05981.Weighted

public section

open Finset
open BooleanFunction (walshChar)

variable {n k j : ℕ}

/-- A matching pair of Walsh monomials is the product of the agreement signs
on the corresponding variables. -/
theorem walsh_mul_agreement (s : Scope n k) (A : Finset ↥s.val) (x y : Assignment n) :
    walshChar A (forbiddenSigns s x) * walshChar A (forbiddenSigns s y) =
      ∏ i ∈ A, agreement x y i.val := by
  rw [BooleanFunction.walshChar_def, BooleanFunction.walshChar_def, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  cases hx : x i.val <;> cases hy : y i.val <;>
    simp [forbiddenSigns, agreement, hx, hy]

/-- A subset of the literal positions can be viewed as the same subset
in the ambient variable set. -/
private theorem sum_subtype (s : Scope n k) (z : Fin n → ℝ) (j : ℕ) :
    (∑ A ∈ powersetCard j (univ : Finset ↥s.val), ∏ i ∈ A, z i.val) =
      ∑ A ∈ powersetCard j s.val, ∏ i ∈ A, z i := by
  let e := Function.Embedding.subtype (fun i ↦ i ∈ s.val)
  have he : (univ : Finset ↥s.val).map e = s.val := attach_map_val
  have hp := powersetCard_map e j (univ : Finset ↥s.val)
  rw [he] at hp
  rw [hp, sum_map]
  exact sum_congr rfl fun A _ ↦ (prod_map A e z).symm

/-- Group the surviving terms of a single scope by degree. -/
theorem high_by_degree (s : Scope n k) (x y : Assignment n) :
    (∑ A ∈ high s, walshChar A (forbiddenSigns s x) * walshChar A (forbiddenSigns s y)) =
      ∑ j ∈ Icc 4 k, ∑ A ∈ powersetCard j s.val, ∏ i ∈ A, agreement x y i := by
  have hmap : ∀ A ∈ high s, A.card ∈ Icc 4 k := by
    intro A ha
    refine mem_Icc.mpr ⟨(mem_filter.mp ha).2, ?_⟩
    exact (card_le_univ A).trans_eq
      ((Fintype.card_coe s.val).trans (mem_powersetCard.mp s.property).2)
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun j hj ↦ ?_
  have hfilter : (high s).filter (fun A ↦ A.card = j) = powersetCard j univ := by
    ext A
    simp only [high, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact and_iff_right_of_imp fun h ↦ h.symm ▸ (mem_Icc.mp hj).1
  rw [hfilter, ← sum_subtype]
  exact sum_congr rfl fun A _ ↦ walsh_mul_agreement s A x y

/-- Counting pairs consisting of a scope and a distinguished subset of size
`j`. A fixed subset occurs once for each choice of the `k - j` other variables. -/
theorem sum_scope_subsets (hjk : j ≤ k) (f : Finset (Fin n) → ℝ) :
    (∑ s : Scope n k, ∑ A ∈ powersetCard j s.val, f A) =
      ((n - j).choose (k - j) : ℝ) * ∑ A ∈ powersetCard j univ, f A := by
  have he (s : Finset (Fin n)) :
      powersetCard j s = (powersetCard j univ).filter (· ⊆ s) := by
    ext A
    simp [mem_powersetCard, and_comm]
  rw [sum_coe_sort _ (fun s ↦ ∑ A ∈ powersetCard j s, f A)]
  calc
    _ = ∑ s ∈ powersetCard k univ, ∑ A ∈ powersetCard j univ, if A ⊆ s then f A else 0 :=
      sum_congr rfl fun s _ ↦ by rw [← sum_filter, ← he]
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun A hA ↦ ?_
      have ha := (mem_powersetCard.mp hA).2
      rw [← sum_filter, sum_const, nsmul_eq_mul,
        card_filter_powersetCard_subset _ _ _ (subset_univ _) (ha.le.trans hjk), ha, card_fin]

/-- Selecting a scope uniformly and summing a product over its subsets of
size `j` gives `k.choose j` times the uniform without-replacement average. -/
theorem scope_averageProd (hjk : j ≤ k) (hkn : k ≤ n) (z : Fin n → ℝ) :
    (∑ s : Scope n k, ∑ A ∈ powersetCard j s.val, ∏ i ∈ A, z i) / n.choose k =
      (k.choose j : ℝ) * averageProd z j := by
  have hk : 0 < n.choose k := Nat.choose_pos hkn
  have hj : 0 < n.choose j := Nat.choose_pos (hjk.trans hkn)
  have hchoose : (n.choose k : ℝ) * k.choose j = n.choose j * ((n - j).choose (k - j) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := n) hjk
  rw [sum_scope_subsets hjk (fun A ↦ ∏ i ∈ A, z i), averageProd, ite_eq_left (hjk.trans hkn)]
  field_simp
  linear_combination -(∑ A ∈ powersetCard j univ, ∏ i ∈ A, z i) * hchoose

/-- Appendix A, the overlap representation of the normalized one-clause deviation. -/
theorem deviation_average (hk : 16 ≤ k) (hkn : k ≤ n) (x y : Assignment n) :
    deviation hkn x y = (((2 : ℝ) ^ k)⁻¹ ^ 2 / center k ^ 2) *
      ∑ j ∈ Icc 4 k, (k.choose j : ℝ) * averageProd (agreement x y) j := by
  rw [deviation_eq hk hkn]
  simp_rw [high_by_degree]
  rw [sum_comm, sum_div]
  exact congrArg (_ * ·) (sum_congr rfl fun _ hj ↦ scope_averageProd (mem_Icc.mp hj).2 hkn _)

end

end Papers.arxiv_2611_05981.Weighted
