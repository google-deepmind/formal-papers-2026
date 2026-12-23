/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, "Sharp Bounds for the Reduced
   Sigma Index of Trees", arXiv:2612.31391 (v1), https://arxiv.org/abs/2612.31391.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2612_31391.Defs
public import Papers.arxiv_2612_31391.Rooted
import Papers.arxiv_2612_31391.Identities
import Papers.arxiv_2612_31391.Structure
import Papers.arxiv_2612_31391.Reduced

/-!
# Section 4: the Sigma index versus the order

* `proposition_4_1`: Proposition 4.1, `σ(T) ≤ σ_red(T)` with equality exactly for stars;
* `theorem_4_2`: Theorem 4.2, `max{2, Δ} ≤ n₁ ≤ σ(T) ≤ (n - 1)(n - 2)²` (Eq. (12)), with
  `σ(T) = 2` exactly for paths and `σ(T) = (n - 1)(n - 2)²` exactly for stars.

Both proofs root the tree and write edge sums as sums over the non-root vertices `w` of a term
depending on `w` and its parent (`sum_edges_eq_sum_par`).
-/

public section

namespace Papers.arxiv_2612_31391

open SimpleGraph Finset

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- The sigma index of a tree as a sum over the non-root vertices. -/
theorem sigma_eq_sum_par [DecidableEq V] (ρ : V) (hT : T.IsTree) :
    sigma T = ∑ w ∈ univ.erase ρ, ((T.degree w : ℤ) - T.degree (par T ρ w)) ^ 2 := by
  rw [sigma, sum_edges_eq_sum_par ρ hT]
  simp only [Sym2.lift_mk]

/-- Eq. (6) for a tree, as a sum over the non-root vertices. -/
theorem sigmaRed_sub_sigma_eq_sum_par [DecidableEq V] (ρ : V) (hT : T.IsTree) :
    sigmaRed T - sigma T =
      2 * ∑ w ∈ univ.erase ρ, ((T.degree w : ℤ) - 1) * ((T.degree (par T ρ w) : ℤ) - 1) := by
  obtain ⟨h6, -⟩ := sigmaRed_sub_sigma T
  rw [h6, sum_edges_eq_sum_par ρ hT]
  simp only [Sym2.lift_mk]

/-- The number of leaves as a sum over the vertices other than a non-leaf `ρ`. -/
theorem numLeaves_eq_sum_erase [DecidableEq V] {ρ : V} (hρ : T.degree ρ ≠ 1) :
    (numLeaves T : ℤ) = ∑ w ∈ univ.erase ρ, if T.degree w = 1 then (1 : ℤ) else 0 := by
  rw [sum_boole, numLeaves, filter_erase, erase_eq_of_notMem]
  rw [mem_filter_univ]
  exact hρ

/-! ### Proposition 4.1 -/

/-- If two vertices have degree at least two, some edge `s(b, par b)` (rooted at `a`) joins two
vertices of degree at least two. -/
theorem sigma_lt_sigmaRed_of_two_lt (hT : T.IsTree) (hn : 2 ≤ Fintype.card V)
    {a b : V} (hab : b ≠ a) (ha : 2 ≤ T.degree a) (hb : 2 ≤ T.degree b) :
    sigma T < sigmaRed T := by
  classical
  have hd := one_le_degree hT hn
  have hterm : ∀ w, 0 ≤ ((T.degree w : ℤ) - 1) * ((T.degree (par T a w) : ℤ) - 1) := fun w => by
    have h1 := hd w
    have h2 := hd (par T a w)
    exact mul_nonneg (by omega) (by omega)
  have hpar : 2 ≤ T.degree (par T a b) := by
    by_cases hp : par T a b = a
    · rw [hp]
      exact ha
    · exact two_le_degree_par a hT hab hp
  have hle : ((T.degree b : ℤ) - 1) * ((T.degree (par T a b) : ℤ) - 1) ≤
      ∑ w ∈ univ.erase a, ((T.degree w : ℤ) - 1) * ((T.degree (par T a w) : ℤ) - 1) :=
    single_le_sum (f := fun w => ((T.degree w : ℤ) - 1) * ((T.degree (par T a w) : ℤ) - 1))
      (fun w _ => hterm w) (mem_erase.mpr ⟨hab, mem_univ b⟩)
  have h1 : (1 : ℤ) ≤ ((T.degree b : ℤ) - 1) * ((T.degree (par T a b) : ℤ) - 1) :=
    one_le_mul_of_one_le_of_one_le (by omega) (by omega)
  have h0 := sigmaRed_sub_sigma_eq_sum_par a hT
  linarith

/-- If at most one vertex has degree at least two, every edge has a leaf as an end, so the sum in
Eq. (6) vanishes. -/
theorem sigma_eq_sigmaRed_of_card_le_one (hT : T.IsTree)
    (h : #{v | 2 ≤ T.degree v} ≤ 1) : sigma T = sigmaRed T := by
  classical
  obtain ⟨ρ⟩ := hT.connected.nonempty
  have hz : ∑ w ∈ univ.erase ρ, ((T.degree w : ℤ) - 1) * ((T.degree (par T ρ w) : ℤ) - 1) = 0 :=
    sum_eq_zero fun w hw => by
      have hwρ := (mem_erase.mp hw).1
      have hadj := adj_par ρ hT hwρ
      by_cases hw2 : 2 ≤ T.degree w
      · have hp : T.degree (par T ρ w) ≤ 1 := by
          by_contra hp
          exact hadj.ne (card_le_one.mp h w ((mem_filter_univ w).mpr hw2) (par T ρ w)
            ((mem_filter_univ _).mpr (by omega)))
        have hp1 : T.degree (par T ρ w) = 1 := by
          have := (T.degree_pos_iff_exists_adj (par T ρ w)).mpr ⟨w, hadj.symm⟩
          omega
        simp [hp1]
      · have hw1 : T.degree w = 1 := by
          have := one_le_degree_of_ne ρ hT hwρ
          omega
        simp [hw1]
  have h0 := sigmaRed_sub_sigma_eq_sum_par ρ hT
  linarith

/-- **Proposition 4.1.** For every tree `T` of order `n ≥ 2`, `σ(T) ≤ σ_red(T)`, with equality
if and only if `T` is a star. -/
theorem proposition_4_1 (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    sigma T ≤ sigmaRed T ∧ (sigma T = sigmaRed T ↔ IsStarGraph T) := by
  classical
  obtain ⟨ρ⟩ := hT.connected.nonempty
  have hd := one_le_degree hT hn
  have hE : 0 ≤ ∑ w ∈ univ.erase ρ, ((T.degree w : ℤ) - 1) * ((T.degree (par T ρ w) : ℤ) - 1) :=
    sum_nonneg fun w _ => by
      have h1 := hd w
      have h2 := hd (par T ρ w)
      exact mul_nonneg (by omega) (by omega)
  have h0 := sigmaRed_sub_sigma_eq_sum_par ρ hT
  refine ⟨by linarith, ?_⟩
  rw [isStarGraph_iff hT]
  constructor
  · intro h
    by_contra hc
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (not_le.mp hc)
    rw [mem_filter_univ] at ha hb
    exact (sigma_lt_sigmaRed_of_two_lt hT hn (fun e => hab e.symm) ha hb).ne h
  · exact sigma_eq_sigmaRed_of_card_le_one hT

/-! ### Theorem 4.2 -/

/-- In a tree of order at least three, `n₁ ≤ σ(T)`: the edge at each leaf contributes at least
one. -/
theorem numLeaves_le_sigma (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    (numLeaves T : ℤ) ≤ sigma T := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_two_le_degree hT hn
  rw [sigma_eq_sum_par ρ hT, numLeaves_eq_sum_erase (ρ := ρ) (by omega)]
  refine sum_le_sum fun w hw => ?_
  split_ifs with h1
  · have hwρ := (mem_erase.mp hw).1
    have hadj := adj_par ρ hT hwρ
    have hp : 2 ≤ T.degree (par T ρ w) := by
      have := one_le_degree hT (by omega) (par T ρ w)
      by_contra hp
      exact not_adj_of_degree_eq_one hT hn h1 (by omega) hadj
    have h := mul_nonneg (show (0 : ℤ) ≤ -1 - ((T.degree w : ℤ) - T.degree (par T ρ w)) by omega)
      (show (0 : ℤ) ≤ 1 - ((T.degree w : ℤ) - T.degree (par T ρ w)) by omega)
    nlinarith [h]
  · positivity

/-- In a tree of order at least three all of whose degrees are at most two, `σ(T) = n₁`. -/
theorem sigma_eq_numLeaves_of_degree_le_two (hT : T.IsTree) (hn : 3 ≤ Fintype.card V)
    (h : ∀ v, T.degree v ≤ 2) : sigma T = numLeaves T := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_two_le_degree hT hn
  rw [sigma_eq_sum_par ρ hT, numLeaves_eq_sum_erase (ρ := ρ) (by omega)]
  refine sum_congr rfl fun w hw => ?_
  have hwρ := (mem_erase.mp hw).1
  have hp : T.degree (par T ρ w) = 2 := by
    by_cases hpr : par T ρ w = ρ
    · rw [hpr]
      have := h ρ
      omega
    · have := two_le_degree_par ρ hT hwρ hpr
      have := h (par T ρ w)
      omega
  have h1 := one_le_degree hT (by omega) w
  have h2 := h w
  rw [hp]
  split_ifs with hw1
  · norm_num [hw1]
  · have hw2 : T.degree w = 2 := by omega
    norm_num [hw2]

/-- A tree all of whose degrees are at most two has exactly two leaves. -/
theorem numLeaves_eq_two_of_degree_le_two (hT : T.IsTree) (hn : 2 ≤ Fintype.card V)
    (h : ∀ v, T.degree v ≤ 2) : numLeaves T = 2 := by
  have he := numLeaves_eq hT hn
  have hz : ∑ v, max ((T.degree v : ℤ) - 2) 0 = 0 :=
    sum_eq_zero fun v _ => max_eq_right (by have := h v; omega)
  omega

/-- **Theorem 4.2.** Let `T` be a tree of order `n ≥ 3` with `n₁` leaves and maximum degree `Δ`.
Then `max{2, Δ} ≤ n₁ ≤ σ(T) ≤ (n - 1)(n - 2)²` (Eq. (12)). The equality `σ(T) = 2` holds if and
only if `T` is the path `P_n`, and `σ(T) = (n - 1)(n - 2)²` holds if and only if `T` is the star
`S_n`. -/
theorem theorem_4_2 (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    max 2 T.maxDegree ≤ numLeaves T ∧ (numLeaves T : ℤ) ≤ sigma T ∧
      sigma T ≤ ((Fintype.card V : ℤ) - 1) * ((Fintype.card V : ℤ) - 2) ^ 2 ∧
      (sigma T = 2 ↔ IsPathGraph T) ∧
      (sigma T = ((Fintype.card V : ℤ) - 1) * ((Fintype.card V : ℤ) - 2) ^ 2 ↔
        IsStarGraph T) := by
  obtain ⟨hle, hstar⟩ := proposition_4_1 hT (by omega)
  obtain ⟨-, hu, -, hue⟩ := theorem_3_1 hT hn
  have hl := numLeaves_le_sigma hT hn
  have h2 := two_le_numLeaves hT (by omega)
  refine ⟨max_le h2 (maxDegree_le_numLeaves hT (by omega)), hl, hle.trans hu, ?_, ?_⟩
  · rw [isPathGraph_iff hT (by omega)]
    constructor
    · intro h
      exact degree_le_two_of_numLeaves_eq_two hT (by omega) (by omega)
    · intro h
      rw [sigma_eq_numLeaves_of_degree_le_two hT hn h,
        numLeaves_eq_two_of_degree_le_two hT (by omega) h]
      rfl
  · constructor
    · intro h
      exact hue.mp (le_antisymm hu (h ▸ hle))
    · intro h
      rw [hstar.mpr h]
      exact hue.mpr h

end Papers.arxiv_2612_31391
