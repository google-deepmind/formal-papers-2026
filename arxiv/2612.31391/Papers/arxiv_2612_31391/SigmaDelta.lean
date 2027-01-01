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
public import Papers.arxiv_2612_31391.Identities
import Papers.arxiv_2612_31391.Structure
import Papers.arxiv_2612_31391.Spider
import Papers.arxiv_2612_31391.Reduced
import Papers.arxiv_2612_31391.Sigma
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Theorem 4.3: the Sigma index versus the maximum degree

* `theorem_4_3`: Theorem 4.3, `σ(T) ≥ Δ²(Δ - 1)² / (n - 1)` (Eq. (13)) for every tree of order
  `n ≥ 3`, with equality exactly for the star `S_n` and the spider `S_{2,2,2}`;
* `theorem_4_3_int`: the same statement after clearing the denominator.

The proof follows the paper. Root the tree at a vertex `ρ` of maximum degree `Δ`. For each
neighbour `u` of `ρ`, the *branch* `B_u` is the set of vertices whose path to `ρ` passes through
`u`. A deepest vertex `ℓ` of `B_u` is a leaf, and the path from `ℓ` to `ρ` (`k` edges inside
`B_u`) has degree differences summing to `1 - Δ`. Cauchy–Schwarz gives
`k · ∑ δ² ≥ (Δ - 1)²`, hence `|B_u| · A_u ≥ (Δ - 1)²`, where `A_u` is the part of `σ(T)` carried by
the edges `x — par x` with `x ∈ B_u` (Eq. (14), first inequality). The second Cauchy–Schwarz step
of Eq. (14) is carried out with the tangent-line bound
`(n - 1)² A_u ≥ (Δ - 1)² (2 (n - 1) Δ - Δ² |B_u|)`, summed over the `Δ` branches.

In the equality case every branch has `(n - 1) / Δ` vertices, consists of a single path, and
`|B_u| · A_u = (Δ - 1)²`. Branches of size one give the star. Otherwise every non-root vertex has
degree at most two, and `A_u ≥ (Δ - 2)² + 1` forces `Δ = 3` and branches of size two, that is
`T ≅ S_{2,2,2}`.
-/

public section

namespace Papers.arxiv_2612_31391

open SimpleGraph Finset

section Defs

variable {V : Type*} [Fintype V]

/-- The branch of the tree `T` rooted at `ρ` through `u`: the vertices `x ≠ ρ` whose path to `ρ`
enters `ρ` through `u` (that is, `top T ρ x = u`). -/
noncomputable def branch [DecidableEq V] (T : SimpleGraph V) (ρ u : V) : Finset V :=
  {x ∈ univ.erase ρ | top T ρ x = u}

/-- The degree difference `d(x) - d(par x)` along the edge from `x` to its parent. -/
noncomputable def parDiff (T : SimpleGraph V) [DecidableRel T.Adj] (ρ x : V) : ℤ :=
  (T.degree x : ℤ) - T.degree (par T ρ x)

end Defs

/-! ### Two elementary integer inequalities -/

/-- The tangent-line form of `c² / b ≥ c² (2 N Δ - Δ² b) / N²`. -/
theorem tangent_bound {b A c N d : ℤ} (hb : 0 < b) (h : c ^ 2 ≤ b * A) :
    c ^ 2 * (2 * N * d - d ^ 2 * b) ≤ N ^ 2 * A := by
  have key : b * (N ^ 2 * A - c ^ 2 * (2 * N * d - d ^ 2 * b)) =
      N ^ 2 * (b * A - c ^ 2) + c ^ 2 * (N - d * b) ^ 2 := by ring
  have h0 : 0 ≤ b * (N ^ 2 * A - c ^ 2 * (2 * N * d - d ^ 2 * b)) := by
    rw [key]
    exact add_nonneg (mul_nonneg (sq_nonneg N) (by linarith)) (mul_nonneg (sq_nonneg c)
      (sq_nonneg _))
  nlinarith

/-- The equality case of `tangent_bound`. -/
theorem tangent_eq {b A c N d : ℤ} (h : c ^ 2 ≤ b * A) (hc : c ≠ 0) (hN : N ≠ 0)
    (he : N ^ 2 * A = c ^ 2 * (2 * N * d - d ^ 2 * b)) : b * A = c ^ 2 ∧ N = d * b := by
  have key : N ^ 2 * (b * A - c ^ 2) + c ^ 2 * (N - d * b) ^ 2 = 0 := by
    linear_combination b * he
  have h1 : 0 ≤ N ^ 2 * (b * A - c ^ 2) := mul_nonneg (sq_nonneg N) (by linarith)
  have h2 : 0 ≤ c ^ 2 * (N - d * b) ^ 2 := mul_nonneg (sq_nonneg c) (sq_nonneg _)
  have e1 : N ^ 2 * (b * A - c ^ 2) = 0 := by linarith
  have e2 : c ^ 2 * (N - d * b) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp e1 with h | h
  · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h) hN
  rcases mul_eq_zero.mp e2 with h' | h'
  · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h') hc
  have h'' := (pow_eq_zero_iff two_ne_zero).mp h'
  exact ⟨by linarith, by linarith⟩

/-- Summing `tangent_bound` over `d` branches whose sizes add up to `N`. -/
theorem sum_tangent {ι : Type*} (s : Finset ι) (b A : ι → ℤ) (c N d : ℤ) (hN : 0 < N)
    (hb : ∀ i ∈ s, 0 < b i) (h : ∀ i ∈ s, c ^ 2 ≤ b i * A i) (hs : (#s : ℤ) = d)
    (hB : ∑ i ∈ s, b i = N) :
    c ^ 2 * d ^ 2 ≤ N * ∑ i ∈ s, A i ∧
      (N * ∑ i ∈ s, A i = c ^ 2 * d ^ 2 → c ≠ 0 → ∀ i ∈ s, b i * A i = c ^ 2 ∧ N = d * b i) := by
  have ht : ∀ i ∈ s, c ^ 2 * (2 * N * d - d ^ 2 * b i) ≤ N ^ 2 * A i :=
    fun i hi => tangent_bound (hb i hi) (h i hi)
  have hsum : ∑ i ∈ s, c ^ 2 * (2 * N * d - d ^ 2 * b i) = N * (c ^ 2 * d ^ 2) := by
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, hs, ← mul_sum, hB]
    ring
  have hle := sum_le_sum ht
  rw [hsum, ← mul_sum] at hle
  refine ⟨by nlinarith, fun he hc i hi => ?_⟩
  have hz : ∑ j ∈ s, (N ^ 2 * A j - c ^ 2 * (2 * N * d - d ^ 2 * b j)) = 0 := by
    rw [sum_sub_distrib, hsum, ← mul_sum]
    linear_combination N * he
  have hz' := (sum_eq_zero_iff_of_nonneg fun j hj => sub_nonneg.mpr (ht j hj)).mp hz i hi
  exact tangent_eq (h i hi) hc hN.ne' (by linarith)

/-! ### Branches and chains -/

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

omit [DecidableRel T.Adj] in
theorem mem_branch {ρ u x : V} : x ∈ branch T ρ u ↔ x ≠ ρ ∧ top T ρ x = u := by
  rw [branch, mem_filter, mem_erase, and_iff_left (mem_univ x)]

omit [DecidableRel T.Adj] in
theorem mem_branch_self (ρ : V) {u : V} (hu : T.Adj ρ u) : u ∈ branch T ρ u :=
  mem_branch.mpr ⟨hu.ne.symm, top_of_dist_eq_one ρ (dist_eq_one_iff_adj.mpr hu)⟩

omit [DecidableRel T.Adj] in
theorem child_mem_branch (ρ : V) (hT : T.IsTree) {u w x : V} (hw : w ∈ branch T ρ u)
    (hxρ : x ≠ ρ) (hpx : par T ρ x = w) : x ∈ branch T ρ u := by
  obtain ⟨hwρ, htop⟩ := mem_branch.mp hw
  refine mem_branch.mpr ⟨hxρ, ?_⟩
  rw [← top_par ρ hT hxρ (by rw [hpx]; exact hwρ), hpx]
  exact htop

omit [DecidableRel T.Adj] in
theorem iterate_par_mem_branch (ρ : V) (hT : T.IsTree) {u ℓ : V} (hℓ : ℓ ∈ branch T ρ u)
    {t : ℕ} (ht : t < T.dist ρ ℓ) : (par T ρ)^[t] ℓ ∈ branch T ρ u := by
  obtain ⟨-, htop⟩ := mem_branch.mp hℓ
  exact mem_branch.mpr ⟨iterate_par_ne_root ρ hT ht, (top_iterate ρ hT ℓ t ht).trans htop⟩

omit [Fintype V] [DecidableEq V] [DecidableRel T.Adj] in
theorem eq_of_iterate_par_eq (ρ : V) (hT : T.IsTree) (ℓ : V) {s t : ℕ} (hs : s ≤ T.dist ρ ℓ)
    (ht : t ≤ T.dist ρ ℓ) (h : (par T ρ)^[s] ℓ = (par T ρ)^[t] ℓ) : s = t := by
  have h1 := dist_iterate_par ρ hT ℓ s hs
  have h2 := dist_iterate_par ρ hT ℓ t ht
  rw [h] at h1
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel T.Adj] in
theorem injOn_chain (ρ : V) (hT : T.IsTree) (ℓ : V) :
    Set.InjOn (fun t => (par T ρ)^[t] ℓ) ↑(range (T.dist ρ ℓ)) := fun _ hs _ ht hst =>
  eq_of_iterate_par_eq ρ hT ℓ (mem_range.mp (mem_coe.mp hs)).le
    (mem_range.mp (mem_coe.mp ht)).le hst

omit [DecidableRel T.Adj] in
theorem image_chain_subset (ρ : V) (hT : T.IsTree) {u ℓ : V} (hℓ : ℓ ∈ branch T ρ u) :
    (range (T.dist ρ ℓ)).image (fun t => (par T ρ)^[t] ℓ) ⊆ branch T ρ u := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
  exact iterate_par_mem_branch ρ hT hℓ (mem_range.mp ht)

/-- Eq. (5) for a tree: the sigma index is the sum of the branch contributions. -/
theorem sigma_eq_sum_branch (ρ : V) (hT : T.IsTree) :
    sigma T = ∑ u ∈ T.neighborFinset ρ, ∑ x ∈ branch T ρ u, parDiff T ρ x ^ 2 := by
  rw [sigma_eq_sum_par ρ hT]
  exact (sum_fiberwise_of_maps_to (g := top T ρ)
    (fun x hx => mem_neighborFinset_top ρ hT (mem_erase.mp hx).1) _).symm

/-- The branches partition the `n - 1` non-root vertices. -/
theorem card_sub_one_eq_sum_branch (ρ : V) (hT : T.IsTree) :
    Fintype.card V - 1 = ∑ u ∈ T.neighborFinset ρ, #(branch T ρ u) := by
  have hmaps : ((univ.erase ρ : Finset V) : Set V).MapsTo (top T ρ) (T.neighborFinset ρ) :=
    fun x hx => mem_neighborFinset_top ρ hT (mem_erase.mp (mem_coe.mp hx)).1
  rw [← card_univ, ← card_erase_of_mem (mem_univ ρ)]
  exact card_eq_sum_card_fiberwise hmaps

/-- A deepest vertex of a branch is a leaf. -/
theorem exists_leaf_branch (ρ : V) (hT : T.IsTree) {u : V} (hu : T.Adj ρ u) :
    ∃ ℓ ∈ branch T ρ u, T.degree ℓ = 1 ∧ ∀ x ∈ branch T ρ u, T.dist ρ x ≤ T.dist ρ ℓ := by
  obtain ⟨ℓ, hℓ, hmax⟩ := exists_max_image (branch T ρ u) (T.dist ρ) ⟨u, mem_branch_self ρ hu⟩
  refine ⟨ℓ, hℓ, ?_, hmax⟩
  obtain ⟨hℓρ, -⟩ := mem_branch.mp hℓ
  have h0 : #({x | x ≠ ρ ∧ par T ρ x = ℓ} : Finset V) = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨hxρ, hpx⟩
    have h1 := hmax x (child_mem_branch ρ hT hℓ hxρ hpx)
    have h2 := dist_par ρ hT hxρ
    rw [hpx] at h2
    omega
  rw [degree_eq_of_ne ρ hT hℓρ, h0]

omit [DecidableEq V] in
/-- The degree differences along the path from `ℓ` to the root telescope. -/
theorem sum_chain_parDiff (ρ : V) (hT : T.IsTree) (ℓ : V) :
    ∑ t ∈ range (T.dist ρ ℓ), parDiff T ρ ((par T ρ)^[t] ℓ) =
      (T.degree ℓ : ℤ) - T.degree ρ := by
  have hk := dist_iterate_par ρ hT ℓ (T.dist ρ ℓ) le_rfl
  have hρ : (par T ρ)^[T.dist ρ ℓ] ℓ = ρ := (dist_eq_zero_iff ρ hT).mp (by omega)
  have h := sum_range_sub' (fun t => (T.degree ((par T ρ)^[t] ℓ) : ℤ)) (T.dist ρ ℓ)
  beta_reduce at h
  rw [Function.iterate_zero_apply, hρ] at h
  rw [← h]
  refine sum_congr rfl fun t _ => ?_
  rw [parDiff, Function.iterate_succ_apply']

/-- The edges of the path from `ℓ` to the root carry part of the branch contribution. -/
theorem sum_chain_sq_le (ρ : V) (hT : T.IsTree) {u ℓ : V} (hℓ : ℓ ∈ branch T ρ u) :
    ∑ t ∈ range (T.dist ρ ℓ), parDiff T ρ ((par T ρ)^[t] ℓ) ^ 2 ≤
      ∑ x ∈ branch T ρ u, parDiff T ρ x ^ 2 := by
  have h := sum_image (f := fun x => parDiff T ρ x ^ 2) (injOn_chain ρ hT ℓ)
  calc ∑ t ∈ range (T.dist ρ ℓ), parDiff T ρ ((par T ρ)^[t] ℓ) ^ 2
      = ∑ x ∈ (range (T.dist ρ ℓ)).image (fun t => (par T ρ)^[t] ℓ), parDiff T ρ x ^ 2 :=
        h.symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_chain_subset ρ hT hℓ)
        fun _ _ _ => sq_nonneg _

omit [DecidableEq V] in
/-- Cauchy–Schwarz along the path from a leaf `ℓ` to the root. -/
theorem sq_le_dist_mul_sum_chain (ρ : V) (hT : T.IsTree) {ℓ : V} (hℓ : T.degree ℓ = 1) :
    ((T.degree ρ : ℤ) - 1) ^ 2 ≤
      T.dist ρ ℓ * ∑ t ∈ range (T.dist ρ ℓ), parDiff T ρ ((par T ρ)^[t] ℓ) ^ 2 := by
  have h : (∑ t ∈ range (T.dist ρ ℓ), parDiff T ρ ((par T ρ)^[t] ℓ)) ^ 2 ≤
      (#(range (T.dist ρ ℓ)) : ℤ) * ∑ t ∈ range (T.dist ρ ℓ), parDiff T ρ ((par T ρ)^[t] ℓ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [sum_chain_parDiff ρ hT ℓ, card_range, hℓ, Nat.cast_one] at h
  calc ((T.degree ρ : ℤ) - 1) ^ 2 = (1 - (T.degree ρ : ℤ)) ^ 2 := by ring
    _ ≤ _ := h

/-- If every vertex of a branch lies on the path from a vertex `ℓ` to the root, then every vertex
of the branch has degree at most two. -/
theorem degree_le_two_of_card_branch_le (ρ : V) (hT : T.IsTree) {u ℓ : V}
    (hℓ : ℓ ∈ branch T ρ u) (hb : #(branch T ρ u) ≤ T.dist ρ ℓ) :
    ∀ w ∈ branch T ρ u, T.degree w ≤ 2 := by
  have himg : (range (T.dist ρ ℓ)).image (fun t => (par T ρ)^[t] ℓ) = branch T ρ u := by
    refine eq_of_subset_of_card_le (image_chain_subset ρ hT hℓ) ?_
    rw [card_image_of_injOn (injOn_chain ρ hT ℓ), card_range]
    exact hb
  have hchain : ∀ x ∈ branch T ρ u, ∃ t < T.dist ρ ℓ, (par T ρ)^[t] ℓ = x := by
    intro x hx
    rw [← himg] at hx
    obtain ⟨t, ht, hx⟩ := mem_image.mp hx
    exact ⟨t, mem_range.mp ht, hx⟩
  intro w hw
  obtain ⟨hwρ, -⟩ := mem_branch.mp hw
  have hc : #({x | x ≠ ρ ∧ par T ρ x = w} : Finset V) ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨hxρ, hpx⟩ := (mem_filter_univ x).mp hx
    obtain ⟨hyρ, hpy⟩ := (mem_filter_univ y).mp hy
    obtain ⟨s, hs, rfl⟩ := hchain x (child_mem_branch ρ hT hw hxρ hpx)
    obtain ⟨t, ht, rfl⟩ := hchain y (child_mem_branch ρ hT hw hyρ hpy)
    have h1 := dist_par ρ hT hxρ
    have h2 := dist_par ρ hT hyρ
    rw [hpx] at h1
    rw [hpy] at h2
    have e1 := dist_iterate_par ρ hT ℓ s hs.le
    have e2 := dist_iterate_par ρ hT ℓ t ht.le
    have hst : s = t := by omega
    rw [hst]
  rw [degree_eq_of_ne ρ hT hwρ]
  omega

/-- The first inequality of Eq. (14) for one branch, `|B_u| · A_u ≥ (Δ - 1)²`, and its equality
case: then the branch is a path. -/
theorem branch_bound (ρ : V) (hT : T.IsTree) {u : V} (hu : T.Adj ρ u)
    (hρ : 2 ≤ T.degree ρ) :
    ((T.degree ρ : ℤ) - 1) ^ 2 ≤ #(branch T ρ u) * ∑ x ∈ branch T ρ u, parDiff T ρ x ^ 2 ∧
      ((#(branch T ρ u) : ℤ) * ∑ x ∈ branch T ρ u, parDiff T ρ x ^ 2 ≤ ((T.degree ρ : ℤ) - 1) ^ 2 →
        ∀ w ∈ branch T ρ u, T.degree w ≤ 2) := by
  obtain ⟨ℓ, hℓ, hℓ1, -⟩ := exists_leaf_branch ρ hT hu
  have hCS := sq_le_dist_mul_sum_chain ρ hT hℓ1
  have hSA := sum_chain_sq_le ρ hT hℓ
  have hkb : T.dist ρ ℓ ≤ #(branch T ρ u) := by
    obtain ⟨-, htop⟩ := mem_branch.mp hℓ
    have h := dist_le_card_branch ρ hT ℓ
    rw [htop] at h
    exact h
  have hk : (T.dist ρ ℓ : ℤ) ≤ #(branch T ρ u) := by exact_mod_cast hkb
  have hS0 : 0 ≤ ∑ t ∈ range (T.dist ρ ℓ), parDiff T ρ ((par T ρ)^[t] ℓ) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hk0 : (0 : ℤ) ≤ T.dist ρ ℓ := Nat.cast_nonneg _
  have hc : (1 : ℤ) ≤ ((T.degree ρ : ℤ) - 1) ^ 2 := one_le_pow₀ (by omega)
  refine ⟨hCS.trans (mul_le_mul hk hSA hS0 (Nat.cast_nonneg _)), fun h => ?_⟩
  refine degree_le_two_of_card_branch_le ρ hT hℓ ?_
  by_contra hlt
  have h1 : (T.dist ρ ℓ : ℤ) + 1 ≤ #(branch T ρ u) := by
    have : T.dist ρ ℓ + 1 ≤ #(branch T ρ u) := by omega
    exact_mod_cast this
  have hS1 : 0 < ∑ t ∈ range (T.dist ρ ℓ), parDiff T ρ ((par T ρ)^[t] ℓ) ^ 2 :=
    pos_of_mul_pos_right (by linarith) hk0
  have hA1 : 1 ≤ ∑ x ∈ branch T ρ u, parDiff T ρ x ^ 2 := by linarith
  have hm1 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℤ) ≤ ∑ x ∈ branch T ρ u,
    parDiff T ρ x ^ 2)
  have hm2 := mul_le_mul_of_nonneg_left hSA hk0
  linarith

/-- In the equality case every branch with at least two vertices carries at least
`(Δ - 2)² + 1`: the edge from `u` to the root and the edge at the leaf `ℓ`. -/
theorem sum_branch_ge (ρ : V) (hT : T.IsTree) {u : V} (hu : T.Adj ρ u) (hρ : 2 ≤ T.degree ρ)
    (hdeg : ∀ w ∈ branch T ρ u, T.degree w ≤ 2) (hb : 2 ≤ #(branch T ρ u)) :
    ((T.degree ρ : ℤ) - 2) ^ 2 + 1 ≤ ∑ x ∈ branch T ρ u, parDiff T ρ x ^ 2 := by
  obtain ⟨ℓ, hℓ, hℓ1, hmax⟩ := exists_leaf_branch ρ hT hu
  have hu1 : T.dist ρ u = 1 := dist_eq_one_iff_adj.mpr hu
  have huℓ : u ≠ ℓ := by
    rintro rfl
    obtain ⟨x, hx, hxu⟩ := exists_mem_ne hb u
    obtain ⟨hxρ, hxtop⟩ := mem_branch.mp hx
    have h1 := hmax x hx
    have h0 := dist_pos ρ hT hxρ
    exact hxu (by rw [← hxtop, top_of_dist_eq_one ρ (by omega)])
  obtain ⟨hℓρ, hℓtop⟩ := mem_branch.mp hℓ
  have hdℓ : 2 ≤ T.dist ρ ℓ := by
    have := dist_pos ρ hT hℓρ
    by_contra hlt
    exact huℓ (by rw [← hℓtop, top_of_dist_eq_one ρ (by omega)])
  have hpℓ : par T ρ ℓ ≠ ρ := fun hp => by
    have := (par_eq_root_iff ρ hT hℓρ).mp hp
    omega
  have hδℓ : 1 ≤ parDiff T ρ ℓ ^ 2 := by
    have := two_le_degree_par ρ hT hℓρ hpℓ
    rw [parDiff, hℓ1, Nat.cast_one]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ T.degree (par T ρ ℓ) - 2 by omega)
      (show (0 : ℤ) ≤ T.degree (par T ρ ℓ) by omega)]
  have hpu : par T ρ u = ρ := (par_eq_root_iff ρ hT hu.ne.symm).mpr hu1
  have hδu : ((T.degree ρ : ℤ) - 2) ^ 2 ≤ parDiff T ρ u ^ 2 := by
    have := hdeg u (mem_branch_self ρ hu)
    rw [parDiff, hpu]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 - T.degree u by omega)
      (show (0 : ℤ) ≤ 2 * T.degree ρ - T.degree u - 2 by omega)]
  have hsub : ({u, ℓ} : Finset V) ⊆ branch T ρ u := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_branch_self ρ hu
    · rw [mem_singleton.mp hx]
      exact hℓ
  have h := sum_le_sum_of_subset_of_nonneg (f := fun x => parDiff T ρ x ^ 2) hsub
    fun _ _ _ => sq_nonneg _
  rw [sum_pair huℓ] at h
  linarith

/-- Eq. (14) after clearing denominators, for a root `ρ` of degree at least two, with the data of
the equality case. -/
theorem sigma_bound_root (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) {ρ : V}
    (hρ : 2 ≤ T.degree ρ) :
    ((T.degree ρ : ℤ) - 1) ^ 2 * (T.degree ρ : ℤ) ^ 2 ≤ ((Fintype.card V : ℤ) - 1) * sigma T ∧
      (((Fintype.card V : ℤ) - 1) * sigma T = ((T.degree ρ : ℤ) - 1) ^ 2 * (T.degree ρ : ℤ) ^ 2 →
        ∀ u ∈ T.neighborFinset ρ,
          (#(branch T ρ u) : ℤ) * ∑ x ∈ branch T ρ u, parDiff T ρ x ^ 2 =
              ((T.degree ρ : ℤ) - 1) ^ 2 ∧
            (Fintype.card V : ℤ) - 1 = T.degree ρ * #(branch T ρ u) ∧
            ∀ w ∈ branch T ρ u, T.degree w ≤ 2) := by
  have hadj : ∀ u ∈ T.neighborFinset ρ, T.Adj ρ u := fun u hu => (mem_neighborFinset _ _ _).mp hu
  have hB : ∑ u ∈ T.neighborFinset ρ, (#(branch T ρ u) : ℤ) = (Fintype.card V : ℤ) - 1 := by
    have h := card_sub_one_eq_sum_branch ρ hT
    zify [show 1 ≤ Fintype.card V by omega] at h
    exact h.symm
  have hσ := sigma_eq_sum_branch ρ hT
  obtain ⟨hle, heq⟩ := sum_tangent (T.neighborFinset ρ) (fun u => (#(branch T ρ u) : ℤ))
    (fun u => ∑ x ∈ branch T ρ u, parDiff T ρ x ^ 2) ((T.degree ρ : ℤ) - 1)
    ((Fintype.card V : ℤ) - 1) (T.degree ρ) (by omega)
    (fun u hu => by exact_mod_cast card_pos.mpr ⟨u, mem_branch_self ρ (hadj u hu)⟩)
    (fun u hu => (branch_bound ρ hT (hadj u hu) hρ).1)
    (by rw [card_neighborFinset_eq_degree]) hB
  refine ⟨by rw [hσ]; exact hle, fun he u hu => ?_⟩
  obtain ⟨h1, h2⟩ := heq (by rw [← hσ]; exact he) (by omega) u hu
  exact ⟨h1, h2, (branch_bound ρ hT (hadj u hu) hρ).2 h1.le⟩

omit [DecidableEq V] in
/-- A tree with a vertex of degree `n - 1 ≥ 1` is a star. -/
theorem isStarGraph_of_degree_add_one (hT : T.IsTree) {ρ : V} (hρ : 1 ≤ T.degree ρ)
    (h : T.degree ρ + 1 = Fintype.card V) : IsStarGraph T := by
  classical
  rw [isStarGraph_iff hT]
  have hn : 2 ≤ Fintype.card V := by omega
  have hsum := sum_degree_eq hT
  have e := add_sum_erase univ (fun v => T.degree v) (mem_univ ρ)
  have hrest : ∑ v ∈ univ.erase ρ, (fun _ => 1) v = ∑ v ∈ univ.erase ρ, T.degree v := by
    rw [sum_const, card_erase_of_mem (mem_univ ρ), card_univ, smul_eq_mul, mul_one]
    omega
  have hall := (sum_eq_sum_iff_of_le fun v _ => one_le_degree hT hn v).mp hrest
  refine card_le_one.mpr fun a ha b hb => ?_
  rw [mem_filter_univ] at ha hb
  by_contra hab
  by_cases haρ : a = ρ
  · have := hall b (mem_erase.mpr ⟨fun hbρ => hab (haρ.trans hbρ.symm), mem_univ b⟩)
    omega
  · have := hall a (mem_erase.mpr ⟨haρ, mem_univ a⟩)
    omega

/-- The equality case of Eq. (14): the tree is the star or the spider `S_{2,2,2}`. -/
theorem extremal_of_branches (hT : T.IsTree) {ρ : V} (hρ : 2 ≤ T.degree ρ)
    (h : ∀ u ∈ T.neighborFinset ρ,
      (#(branch T ρ u) : ℤ) * ∑ x ∈ branch T ρ u, parDiff T ρ x ^ 2 =
          ((T.degree ρ : ℤ) - 1) ^ 2 ∧
        (Fintype.card V : ℤ) - 1 = T.degree ρ * #(branch T ρ u) ∧
        ∀ w ∈ branch T ρ u, T.degree w ≤ 2) :
    IsStarGraph T ∨ Nonempty (T ≃g spiderGraph ![2, 2, 2]) := by
  have hadj : ∀ u ∈ T.neighborFinset ρ, T.Adj ρ u := fun u hu => (mem_neighborFinset _ _ _).mp hu
  by_cases hstar : T.degree ρ + 1 = Fintype.card V
  · exact Or.inl (isStarGraph_of_degree_add_one hT (by omega) hstar)
  right
  have hb2 : ∀ u ∈ T.neighborFinset ρ, 2 ≤ #(branch T ρ u) := by
    intro u hu
    obtain ⟨-, hN, -⟩ := h u hu
    have := card_pos.mpr ⟨u, mem_branch_self ρ (hadj u hu)⟩
    by_contra hlt
    have h1 : #(branch T ρ u) = 1 := by omega
    rw [h1, Nat.cast_one, mul_one] at hN
    omega
  have hdeg : ∀ w, w ≠ ρ → T.degree w ≤ 2 := by
    intro w hw
    obtain ⟨-, -, h3⟩ := h _ (mem_neighborFinset_top ρ hT hw)
    exact h3 w (mem_branch.mpr ⟨hw, rfl⟩)
  obtain ⟨u0, hu0⟩ : (T.neighborFinset ρ).Nonempty :=
    card_pos.mp (by rw [card_neighborFinset_eq_degree]; omega)
  have h3 : T.degree ρ = 3 := by
    obtain ⟨hbA, -, hd⟩ := h u0 hu0
    have hA := sum_branch_ge ρ hT (hadj u0 hu0) hρ hd (hb2 u0 hu0)
    have hb : (2 : ℤ) ≤ #(branch T ρ u0) := by exact_mod_cast hb2 u0 hu0
    have hm := mul_le_mul hb hA (by positivity) (by positivity)
    have hsq : ((T.degree ρ : ℤ) - 3) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have := (pow_eq_zero_iff two_ne_zero).mp hsq
    omega
  have h3' : (T.degree ρ : ℤ) = 3 := by exact_mod_cast h3
  have hlegs : ∀ u ∈ T.neighborFinset ρ, #(branch T ρ u) = 2 := by
    intro u hu
    obtain ⟨hbA, -, hd⟩ := h u hu
    have hA := sum_branch_ge ρ hT (hadj u hu) hρ hd (hb2 u hu)
    have hb := hb2 u hu
    rw [h3'] at hbA hA
    by_contra hne
    have hb3 : (3 : ℤ) ≤ #(branch T ρ u) := by
      have : 3 ≤ #(branch T ρ u) := by omega
      exact_mod_cast this
    nlinarith [mul_le_mul hb3 hA (by norm_num) (by positivity)]
  have hcard : #(T.neighborFinset ρ) = 3 := by rw [card_neighborFinset_eq_degree, h3]
  have hvec : ∀ i : Fin 3, (![2, 2, 2] : Fin 3 → ℕ) i = 2 := by decide
  have hl : legs ρ (equivFinOfCardEq hcard).symm = ![2, 2, 2] := by
    funext i
    rw [hvec, legs_def]
    exact hlegs _ ((equivFinOfCardEq hcard).symm i).property
  rw [← hl]
  exact nonempty_iso_spiderGraph ρ hT hdeg _

omit [DecidableEq V] in
/-- Eq. (13) after clearing the denominator, and the forward direction of its equality case. -/
theorem sigma_bound_maxDegree (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    (T.maxDegree : ℤ) ^ 2 * ((T.maxDegree : ℤ) - 1) ^ 2 ≤
        ((Fintype.card V : ℤ) - 1) * sigma T ∧
      (((Fintype.card V : ℤ) - 1) * sigma T =
          (T.maxDegree : ℤ) ^ 2 * ((T.maxDegree : ℤ) - 1) ^ 2 →
        IsStarGraph T ∨ Nonempty (T ≃g spiderGraph ![2, 2, 2])) := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨ρ, hρ⟩ := T.exists_maximal_degree_vertex
  have h2 := two_le_maxDegree hT hn
  rw [hρ] at h2 ⊢
  obtain ⟨hle, heq⟩ := sigma_bound_root hT (by omega) h2
  exact ⟨by linarith, fun he => extremal_of_branches hT h2 (heq (by linarith))⟩

omit [DecidableEq V] in
/-- The maximum degree of a star of order `n ≥ 1` is `n - 1`. -/
theorem maxDegree_add_one_of_isStarGraph [Nonempty V] (h : IsStarGraph T) :
    T.maxDegree + 1 = Fintype.card V := by
  classical
  obtain ⟨c, hc⟩ := h
  have hN : T.neighborFinset c = univ.erase c := by
    ext v
    rw [mem_neighborFinset, hc, starGraph_adj, mem_erase]
    constructor
    · rintro ⟨hne, -⟩
      exact ⟨hne.symm, mem_univ v⟩
    · rintro ⟨hne, -⟩
      exact ⟨hne.symm, Or.inl rfl⟩
  have hd : T.degree c + 1 = Fintype.card V := by
    rw [← card_neighborFinset_eq_degree, hN, card_erase_add_one (mem_univ c), card_univ]
  have h1 := T.degree_le_maxDegree c
  have h2 := T.maxDegree_lt_card_verts
  omega

omit [DecidableEq V] in
/-- **Theorem 4.3** (Eq. (13)), with the denominator cleared: for a tree `T` of order `n ≥ 3`
with maximum degree `Δ`, `Δ²(Δ - 1)² ≤ (n - 1) σ(T)`, with equality if and only if `T` is the star
`S_n` or the spider `S_{2,2,2}`. -/
theorem theorem_4_3_int (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    (T.maxDegree : ℤ) ^ 2 * ((T.maxDegree : ℤ) - 1) ^ 2 ≤
        ((Fintype.card V : ℤ) - 1) * sigma T ∧
      (((Fintype.card V : ℤ) - 1) * sigma T =
          (T.maxDegree : ℤ) ^ 2 * ((T.maxDegree : ℤ) - 1) ^ 2 ↔
        IsStarGraph T ∨ Nonempty (T ≃g spiderGraph ![2, 2, 2])) := by
  obtain ⟨hle, hdir⟩ := sigma_bound_maxDegree hT hn
  refine ⟨hle, hdir, ?_⟩
  rintro (h | h)
  · have : Nonempty V := hT.connected.nonempty
    have hΔ := maxDegree_add_one_of_isStarGraph h
    obtain ⟨-, -, -, -, hst⟩ := theorem_4_2 hT hn
    have hΔ' : (T.maxDegree : ℤ) = (Fintype.card V : ℤ) - 1 := by omega
    rw [hst.mpr h, hΔ']
    ring
  · obtain ⟨φ⟩ := h
    obtain ⟨hc, hΔ, hσ⟩ := facts_of_iso_spider222 φ
    rw [hc, hΔ, hσ]
    norm_num

omit [DecidableEq V] in
/-- **Theorem 4.3.** Let `T` be a tree of order `n ≥ 3` with maximum degree `Δ`. Then
`σ(T) ≥ Δ²(Δ - 1)² / (n - 1)` (Eq. (13)), with equality if and only if `T` is the star `S_n` or
the spider `S_{2,2,2}` of order seven. -/
theorem theorem_4_3 (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    (T.maxDegree : ℝ) ^ 2 * ((T.maxDegree : ℝ) - 1) ^ 2 / ((Fintype.card V : ℝ) - 1) ≤ sigma T ∧
      ((sigma T : ℝ) =
          (T.maxDegree : ℝ) ^ 2 * ((T.maxDegree : ℝ) - 1) ^ 2 / ((Fintype.card V : ℝ) - 1) ↔
        IsStarGraph T ∨ Nonempty (T ≃g spiderGraph ![2, 2, 2])) := by
  obtain ⟨hle, hiff⟩ := theorem_4_3_int hT hn
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  rw [div_le_iff₀ hpos, eq_div_iff hpos.ne', ← hiff]
  refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hle' : (((T.maxDegree : ℤ) ^ 2 * ((T.maxDegree : ℤ) - 1) ^ 2 : ℤ) : ℝ) ≤
        ((((Fintype.card V : ℤ) - 1) * sigma T : ℤ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    linarith
  · have h' : ((((Fintype.card V : ℤ) - 1) * sigma T : ℤ) : ℝ) =
        (((T.maxDegree : ℤ) ^ 2 * ((T.maxDegree : ℤ) - 1) ^ 2 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h'
  · have h' : ((((Fintype.card V : ℤ) - 1) * sigma T : ℤ) : ℝ) =
        (((T.maxDegree : ℤ) ^ 2 * ((T.maxDegree : ℤ) - 1) ^ 2 : ℤ) : ℝ) := by
      rw [h]
    push_cast at h'
    linarith

end Papers.arxiv_2612_31391
