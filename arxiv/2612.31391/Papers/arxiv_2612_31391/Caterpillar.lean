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
import Papers.arxiv_2612_31391.Identities
import Papers.arxiv_2612_31391.Rooted
import Papers.arxiv_2612_31391.Structure

/-!
# Section 5: caterpillars

* `exists_spine`, `exists_adj_spine`: the setting of Section 5. A caterpillar of order `n ≥ 3`
  that is not a star has a spine `v₁ ⋯ v_k` with `k ≥ 2`, and every leaf is adjacent to a spine
  vertex. Conversely (`isCaterpillar_of_isSpine`) a tree with a spine is a caterpillar.
* `proposition_5_1`: Proposition 5.1, Eqs. (15) and (16).
* `corollary_5_2`: Corollary 5.2, Eqs. (17) and (18), for the caterpillar `T_{k,p}`, together
  with its order `n = k(p + 1)`.

The spine is a map `v : Fin k → V` (so `v₁, …, v_k` are `v 0, …, v (k - 1)`), and the degree
sequence of the paper is a function `d : ℕ → ℤ` with `d i = d_T(v_i)` for `1 ≤ i ≤ k`, so the
sums of the paper keep their index ranges.

The proof follows the paper: every edge is either a spine edge or a leaf edge. Formally, twice
`σ(T)` is a sum over ordered pairs of adjacent vertices, which splits into pairs of spine vertices
and pairs involving a leaf; the number of leaves at `v_i` is `d_i` minus its number of spine
neighbours.
-/

public section

namespace Papers.arxiv_2612_31391

open SimpleGraph Finset

/-! ### Sums over the index path `0, 1, …, k - 1` -/

/-- Summing over the neighbours of `i` on the index path `0, 1, …, k - 1`. -/
theorem sum_filter_adjIdx {k : ℕ} (i : Fin k) (g : ℕ → ℤ) :
    ∑ j ∈ ({j | (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i} : Finset (Fin k)), g j =
      (if (i : ℕ) + 1 < k then g (i + 1) else 0) + (if 0 < (i : ℕ) then g (i - 1) else 0) := by
  have hdisj : Disjoint ({j | (i : ℕ) + 1 = j} : Finset (Fin k))
      ({j | (j : ℕ) + 1 = i} : Finset (Fin k)) := by
    rw [disjoint_filter]
    intro j _ h1 h2
    omega
  rw [filter_or, sum_union hdisj, sum_filter, sum_filter,
    Fin.sum_univ_eq_sum_range (fun j => if (i : ℕ) + 1 = j then g j else 0),
    Fin.sum_univ_eq_sum_range (fun j => if j + 1 = (i : ℕ) then g j else 0), sum_ite_eq]
  congr 1
  · exact if_congr mem_range rfl rfl
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · rw [ite_eq_right (by omega)]
    exact sum_eq_zero fun j _ => ite_eq_right (by omega)
  · have hc : ∀ j ∈ range k, (if j + 1 = (i : ℕ) then g j else 0) =
        if (i : ℕ) - 1 = j then g j else 0 :=
      fun j _ => if_congr (by omega) rfl rfl
    rw [ite_eq_left h, sum_congr rfl hc, sum_ite_eq, ite_eq_left (mem_range.mpr (by omega))]

/-- The number of neighbours of `i` on the index path `0, 1, …, k - 1`. -/
theorem card_filter_adjIdx {k : ℕ} (i : Fin k) :
    (#({j | (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i} : Finset (Fin k)) : ℤ) =
      (if (i : ℕ) + 1 < k then 1 else 0) + (if 0 < (i : ℕ) then 1 else 0) := by
  rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact sum_filter_adjIdx i fun _ => 1

/-- Double counting along the index path: each edge `{i, i + 1}` is counted twice. -/
theorem sum_sum_filter_adjIdx (m : ℕ) (f : ℕ → ℕ → ℤ) (hf : ∀ a b, f a b = f b a) :
    ∑ i : Fin (m + 2),
        ∑ j ∈ ({j | (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i} : Finset (Fin (m + 2))), f i j =
      2 * ∑ i ∈ range (m + 1), f i (i + 1) := by
  have hA : ∑ i ∈ range (m + 2), (if i + 1 < m + 2 then f i (i + 1) else 0) =
      ∑ i ∈ range (m + 1), f i (i + 1) := by
    rw [sum_range_succ, ite_eq_right (by omega), add_zero]
    exact sum_congr rfl fun i hi => ite_eq_left (by have := mem_range.mp hi; omega)
  have hB : ∑ i ∈ range (m + 2), (if 0 < i then f i (i - 1) else 0) =
      ∑ i ∈ range (m + 1), f i (i + 1) := by
    rw [sum_range_succ', ite_eq_right (lt_irrefl 0), add_zero]
    exact sum_congr rfl fun i _ => by rw [ite_eq_left (Nat.succ_pos i), Nat.add_sub_cancel, hf]
  rw [sum_congr rfl fun i _ => sum_filter_adjIdx i (f i),
    Fin.sum_univ_eq_sum_range (fun i => (if i + 1 < m + 2 then f i (i + 1) else 0) +
      (if 0 < i then f i (i - 1) else 0)), sum_add_distrib, hA, hB]
  ring

/-- `∑_{i=1}^{n} F(i)` as a sum over `range n`. -/
theorem sum_Icc_one (F : ℕ → ℤ) (n : ℕ) : ∑ i ∈ Icc 1 n, F i = ∑ i ∈ range n, F (i + 1) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact sum_congr rfl fun i _ => by rw [add_comm]

/-- `∑_{i=2}^{m+1} F(i)` as a sum over `range m`. -/
theorem sum_Icc_two (F : ℕ → ℤ) (m : ℕ) :
    ∑ i ∈ Icc 2 (m + 1), F i = ∑ i ∈ range m, F (i + 1 + 1) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, show m + 1 + 1 - 2 = m by omega]
  exact sum_congr rfl fun i _ => by rw [show 2 + i = i + 1 + 1 by omega]

/-- Splitting off the first and the last term of `∑_{i=0}^{m+1} F(i)`. -/
theorem sum_range_ends (F : ℕ → ℤ) (m : ℕ) :
    ∑ i ∈ range (m + 2), F i = F 0 + ∑ i ∈ range m, F (i + 1) + F (m + 1) := by
  rw [sum_range_succ, sum_range_succ']
  ring

/-- Splitting off the first and the last term of `∑_{i=1}^{m+2} F(i)`. -/
theorem sum_Icc_ends (F : ℕ → ℤ) (m : ℕ) :
    ∑ i ∈ Icc 1 (m + 2), F i = F 1 + ∑ i ∈ range m, F (i + 1 + 1) + F (m + 2) := by
  rw [sum_Icc_one, sum_range_ends, Nat.zero_add, show m + 1 + 1 = m + 2 by omega]

/-! ### The spine -/

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- A graph with a nonempty spine has at least three vertices. -/
theorem three_le_card_of_isSpine {k : ℕ} (hk : 1 ≤ k) {v : Fin k → V} (hv : IsSpine T v) :
    3 ≤ Fintype.card V := by
  obtain ⟨-, hS, -⟩ := hv
  have h2 := (hS (v ⟨0, by omega⟩)).mpr ⟨_, rfl⟩
  have := T.degree_lt_card_verts (v ⟨0, by omega⟩)
  omega

/-- A sum over the vertices of a function vanishing at the vertices of degree less than two is a
sum over the spine. -/
theorem sum_eq_sum_spine {k : ℕ} {v : Fin k → V} (hv : IsSpine T v) (F : V → ℤ)
    (hF : ∀ w, T.degree w < 2 → F w = 0) : ∑ w, F w = ∑ i, F (v i) := by
  classical
  obtain ⟨hinj, hS, -⟩ := hv
  rw [← sum_image (s := univ) (g := v) (f := F) fun i _ j _ h => hinj h]
  refine (sum_subset (subset_univ _) fun w _ hw => hF w ?_).symm
  by_contra h2
  obtain ⟨i, rfl⟩ := (hS w).mp (by omega)
  exact hw (mem_image_of_mem v (mem_univ i))

/-- The spine neighbours of the spine vertex `v_i` are the `v_j` with `|i - j| = 1`. -/
theorem neighborFinset_filter_spine [DecidableEq V] {k : ℕ} {v : Fin k → V} (hv : IsSpine T v)
    (i : Fin k) :
    {x ∈ T.neighborFinset (v i) | 2 ≤ T.degree x} =
      ({j | (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i} : Finset (Fin k)).image v := by
  obtain ⟨-, hS, hadj⟩ := hv
  ext x
  rw [mem_filter, mem_neighborFinset, mem_image]
  constructor
  · rintro ⟨hx, h2⟩
    obtain ⟨j, rfl⟩ := (hS x).mp h2
    exact ⟨j, (mem_filter_univ j).mpr ((hadj i j).mp hx), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(hadj i j).mpr ((mem_filter_univ j).mp hj), (hS _).mpr ⟨j, rfl⟩⟩

/-- In a tree of order `n ≥ 3`, the degree of `u` is its number of neighbours of degree at least
two plus its number of leaf neighbours. -/
theorem degree_eq_card_add_card (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) (u : V) :
    (T.degree u : ℤ) = #{x ∈ T.neighborFinset u | 2 ≤ T.degree x} +
      #{x ∈ T.neighborFinset u | T.degree x = 1} := by
  have h := card_filter_add_card_filter_not (s := T.neighborFinset u) (fun x => 2 ≤ T.degree x)
  have hf : ({x ∈ T.neighborFinset u | ¬ 2 ≤ T.degree x} : Finset V) =
      {x ∈ T.neighborFinset u | T.degree x = 1} := by
    refine filter_congr fun x _ => ?_
    have := one_le_degree hT (by omega) x
    omega
  rw [hf, card_neighborFinset_eq_degree] at h
  rw [← h]
  push_cast
  ring

/-- For adjacent vertices of a tree of order `n ≥ 3`, the edge term `(d(u) - d(x))²` is a spine
term (both ends of degree at least two) or a leaf term. -/
theorem sq_sub_eq_split (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) {u x : V} (hux : T.Adj u x) :
    ((T.degree u : ℤ) - T.degree x) ^ 2 =
      (if 2 ≤ T.degree u ∧ 2 ≤ T.degree x then ((T.degree u : ℤ) - T.degree x) ^ 2 else 0) +
        (if T.degree x = 1 then ((T.degree u : ℤ) - 1) ^ 2 else 0) +
        (if T.degree u = 1 then ((T.degree x : ℤ) - 1) ^ 2 else 0) := by
  have hu1 := one_le_degree hT (by omega) u
  have hx1 := one_le_degree hT (by omega) x
  by_cases hu : T.degree u = 1
  · have hx : T.degree x ≠ 1 := fun hx => not_adj_of_degree_eq_one hT hn hu hx hux
    rw [ite_eq_right (by omega), ite_eq_right hx, ite_eq_left hu, hu, Nat.cast_one]
    ring
  · by_cases hx : T.degree x = 1
    · rw [ite_eq_right (by omega), ite_eq_left hx, ite_eq_right hu, hx, Nat.cast_one]
      ring
    · rw [ite_eq_left (by omega), ite_eq_right hx, ite_eq_right hu]
      ring

/-- Twice the Sigma index of a tree of order `n ≥ 3`, split into spine pairs and leaf edges. -/
theorem two_mul_sigma_split (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    2 * sigma T = ∑ u, ∑ x ∈ T.neighborFinset u,
        (if 2 ≤ T.degree u ∧ 2 ≤ T.degree x then ((T.degree u : ℤ) - T.degree x) ^ 2 else 0) +
      2 * ∑ u, (#{x ∈ T.neighborFinset u | T.degree x = 1} : ℤ) * ((T.degree u : ℤ) - 1) ^ 2 := by
  have hs := sum_neighbor_swap T
    (fun a b => if T.degree b = 1 then ((T.degree a : ℤ) - 1) ^ 2 else 0)
  beta_reduce at hs
  have hB : ∀ u, ∑ x ∈ T.neighborFinset u,
      (if T.degree x = 1 then ((T.degree u : ℤ) - 1) ^ 2 else 0) =
        (#{x ∈ T.neighborFinset u | T.degree x = 1} : ℤ) * ((T.degree u : ℤ) - 1) ^ 2 :=
    fun u => by rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [two_mul_sigma, sum_congr rfl fun u _ => sum_congr rfl fun x hx =>
    sq_sub_eq_split hT hn ((mem_neighborFinset T u x).mp hx)]
  simp only [sum_add_distrib]
  rw [hs, sum_congr rfl fun u _ => hB u]
  ring

/-! ### Proposition 5.1 -/

/-- The spine part of `2 σ(T)`. -/
theorem sum_spine_pairs {k : ℕ} {v : Fin k → V} (hv : IsSpine T v)
    (d : ℕ → ℤ) (hd : ∀ i : Fin k, (T.degree (v i) : ℤ) = d (i + 1)) :
    ∑ u, ∑ x ∈ T.neighborFinset u,
        (if 2 ≤ T.degree u ∧ 2 ≤ T.degree x then ((T.degree u : ℤ) - T.degree x) ^ 2 else 0) =
      ∑ i : Fin k, ∑ j ∈ ({j | (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i} : Finset (Fin k)),
        (d (i + 1) - d (j + 1)) ^ 2 := by
  classical
  obtain ⟨hinj, hS, hadj⟩ := id hv
  rw [sum_eq_sum_spine hv _ fun u hu => sum_eq_zero fun x _ => ite_eq_right (by omega)]
  refine sum_congr rfl fun i _ => ?_
  have h2i : 2 ≤ T.degree (v i) := (hS _).mpr ⟨i, rfl⟩
  calc _ = ∑ x ∈ T.neighborFinset (v i),
        (if 2 ≤ T.degree x then ((T.degree (v i) : ℤ) - T.degree x) ^ 2 else 0) :=
        sum_congr rfl fun x _ => if_congr (and_iff_right h2i) rfl rfl
    _ = _ := by
      rw [← sum_filter, neighborFinset_filter_spine hv i, sum_image fun a _ b _ h => hinj h]
      exact sum_congr rfl fun j _ => by rw [hd, hd]

/-- The leaf part of `σ(T)`: the spine vertex `v_i` carries `d_i` minus its number of spine
neighbours leaves. -/
theorem sum_leaf_edges (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) {v : Fin k → V} (hv : IsSpine T v)
    (d : ℕ → ℤ) (hd : ∀ i : Fin k, (T.degree (v i) : ℤ) = d (i + 1)) :
    ∑ u, (#{x ∈ T.neighborFinset u | T.degree x = 1} : ℤ) * ((T.degree u : ℤ) - 1) ^ 2 =
      ∑ i ∈ range k, (d (i + 1) - ((if i + 1 < k then 1 else 0) + (if 0 < i then 1 else 0))) *
        (d (i + 1) - 1) ^ 2 := by
  classical
  have hn := three_le_card_of_isSpine hk hv
  obtain ⟨hinj, -, -⟩ := id hv
  have hF : ∀ u, T.degree u < 2 →
      (#{x ∈ T.neighborFinset u | T.degree x = 1} : ℤ) * ((T.degree u : ℤ) - 1) ^ 2 = 0 := by
    intro u hu
    have h1 : T.degree u = 1 := by
      have := one_le_degree hT (by omega) u
      omega
    rw [h1, Nat.cast_one, sub_self]
    ring
  rw [sum_eq_sum_spine hv _ hF, ← Fin.sum_univ_eq_sum_range (fun i =>
    (d (i + 1) - ((if i + 1 < k then 1 else 0) + (if 0 < i then 1 else 0))) * (d (i + 1) - 1) ^ 2)]
  refine sum_congr rfl fun i _ => ?_
  have hsplit := degree_eq_card_add_card hT hn (v i)
  rw [neighborFinset_filter_spine hv i, card_image_of_injective _ hinj, card_filter_adjIdx,
    hd] at hsplit
  rw [hd, hsplit]
  ring

/-- Eq. (15) of Proposition 5.1. -/
theorem sigma_spine (hT : T.IsTree) {k : ℕ} (hk : 2 ≤ k) {v : Fin k → V} (hv : IsSpine T v)
    (d : ℕ → ℤ) (hd : ∀ i (hi : i < k), d (i + 1) = T.degree (v ⟨i, hi⟩)) :
    sigma T = ∑ i ∈ Icc 1 (k - 1), (d i - d (i + 1)) ^ 2 + (d 1 - 1) ^ 3 + (d k - 1) ^ 3 +
      ∑ i ∈ Icc 2 (k - 1), (d i - 2) * (d i - 1) ^ 2 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hd' : ∀ i : Fin (m + 2), (T.degree (v i) : ℤ) = d (i + 1) := fun i => (hd i i.isLt).symm
  have h2 := two_mul_sigma_split hT (three_le_card_of_isSpine (by omega) hv)
  rw [sum_spine_pairs hv d hd', sum_leaf_edges hT (by omega) hv d hd',
    sum_sum_filter_adjIdx m (fun a b => (d (a + 1) - d (b + 1)) ^ 2) fun a b => by ring] at h2
  have hmid : ∀ i ∈ range m, (d (i + 1 + 1) - ((if i + 1 + 1 < m + 2 then 1 else 0) +
      (if 0 < i + 1 then 1 else 0))) * (d (i + 1 + 1) - 1) ^ 2 =
      (d (i + 1 + 1) - 2) * (d (i + 1 + 1) - 1) ^ 2 := fun i hi => by
    rw [ite_eq_left (by have := mem_range.mp hi; omega), ite_eq_left (Nat.succ_pos i)]
    ring
  have hL : ∑ i ∈ range (m + 2), (d (i + 1) - ((if i + 1 < m + 2 then 1 else 0) +
      (if 0 < i then 1 else 0))) * (d (i + 1) - 1) ^ 2 =
      (d 1 - 1) ^ 3 + (d (m + 2) - 1) ^ 3 +
        ∑ i ∈ range m, (d (i + 1 + 1) - 2) * (d (i + 1 + 1) - 1) ^ 2 := by
    rw [sum_range_ends, sum_congr rfl hmid, ite_eq_left (by omega : 0 + 1 < m + 2),
      ite_eq_right (lt_irrefl 0), ite_eq_right (by omega : ¬ m + 1 + 1 < m + 2),
      ite_eq_left (by omega : 0 < m + 1), Nat.zero_add, show m + 1 + 1 = m + 2 by omega]
    ring
  rw [hL] at h2
  rw [show m + 2 - 1 = m + 1 by omega, sum_Icc_one, sum_Icc_two]
  linarith

/-- Eq. (16) of Proposition 5.1. -/
theorem sigmaRed_spine {k : ℕ} {v : Fin k → V} (hv : IsSpine T v) (d : ℕ → ℤ)
    (hd : ∀ i (hi : i < k), d (i + 1) = T.degree (v ⟨i, hi⟩)) :
    sigmaRed T = ∑ i ∈ Icc 1 k, d i * (d i - 1) ^ 2 := by
  have hF : ∀ w, T.degree w < 2 → (T.degree w : ℤ) * ((T.degree w : ℤ) - 1) ^ 2 = 0 := by
    intro w hw
    rcases (by omega : T.degree w = 0 ∨ T.degree w = 1) with h | h <;> rw [h] <;> norm_num
  rw [sigmaRed_eq_sum, sum_eq_sum_spine hv _ hF, sum_Icc_one,
    ← Fin.sum_univ_eq_sum_range (fun i => d (i + 1) * (d (i + 1) - 1) ^ 2)]
  exact sum_congr rfl fun i _ => by rw [← hd i i.isLt]

/-- **Proposition 5.1.** Let `T` be a caterpillar whose spine (the path induced by the vertices of
degree at least two) is `v₁ v₂ ⋯ v_k` with `k ≥ 2`, and let `d_i = d_T(v_i)`. Then
`σ(T) = ∑_{i=1}^{k-1} (d_i - d_{i+1})² + (d_1 - 1)³ + (d_k - 1)³ +
∑_{i=2}^{k-1} (d_i - 2)(d_i - 1)²` (Eq. (15)) and `σ_red(T) = ∑_{i=1}^{k} d_i (d_i - 1)²`
(Eq. (16)). -/
theorem proposition_5_1 (hc : IsCaterpillar T) {k : ℕ} (hk : 2 ≤ k) {v : Fin k → V}
    (hv : IsSpine T v) (d : ℕ → ℤ) (hd : ∀ i (hi : i < k), d (i + 1) = T.degree (v ⟨i, hi⟩)) :
    sigma T = ∑ i ∈ Icc 1 (k - 1), (d i - d (i + 1)) ^ 2 + (d 1 - 1) ^ 3 + (d k - 1) ^ 3 +
        ∑ i ∈ Icc 2 (k - 1), (d i - 2) * (d i - 1) ^ 2 ∧
      sigmaRed T = ∑ i ∈ Icc 1 k, d i * (d i - 1) ^ 2 := by
  obtain ⟨hT, -⟩ := hc
  exact ⟨sigma_spine hT hk hv d hd, sigmaRed_spine hv d hd⟩

/-! ### The setting of Section 5 -/

/-- A tree with a spine is a caterpillar. -/
theorem isCaterpillar_of_isSpine (hT : T.IsTree) {k : ℕ} {v : Fin k → V} (hv : IsSpine T v) :
    IsCaterpillar T := by
  obtain ⟨hinj, hS, hadj⟩ := hv
  let f : Fin k → {w | 2 ≤ T.degree w} := fun i => ⟨v i, (hS _).mpr ⟨i, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => hinj (congrArg Subtype.val h), fun w => ?_⟩
    obtain ⟨i, hi⟩ := (hS w.val).mp w.property
    exact ⟨i, Subtype.ext hi⟩
  let φ : pathGraph k ≃g T.induce {w | 2 ≤ T.degree w} :=
    { toEquiv := Equiv.ofBijective f hf
      map_rel_iff' := fun {i j} => by
        rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, induce_adj, pathGraph_adj]
        exact hadj i j }
  exact ⟨hT, k, ⟨φ.symm⟩⟩

/-- The setting of Section 5: a caterpillar of order `n ≥ 3` that is not a star has a spine
`v₁ ⋯ v_k` with `k ≥ 2`. -/
theorem exists_spine (hc : IsCaterpillar T) (hstar : ¬ IsStarGraph T) :
    ∃ k, 2 ≤ k ∧ ∃ v : Fin k → V, IsSpine T v := by
  obtain ⟨hT, k, ⟨φ⟩⟩ := hc
  let v : Fin k → V := fun i => (φ.symm i).val
  have hS : ∀ w, 2 ≤ T.degree w ↔ w ∈ Set.range v := fun w =>
    ⟨fun hw => ⟨φ ⟨w, hw⟩, congrArg Subtype.val (φ.symm_apply_apply ⟨w, hw⟩)⟩, by
      rintro ⟨i, rfl⟩
      exact (φ.symm i).property⟩
  have hv : IsSpine T v := by
    refine ⟨fun i j h => φ.symm.injective (Subtype.ext h), hS, fun i j => ?_⟩
    rw [← pathGraph_adj, ← φ.symm.map_adj_iff, induce_adj]
  refine ⟨k, ?_, v, hv⟩
  by_contra hk
  refine hstar ((isStarGraph_iff hT).mpr (card_le_one.mpr fun a ha b hb => ?_))
  obtain ⟨i, rfl⟩ := (hS a).mp ((mem_filter_univ a).mp ha)
  obtain ⟨j, rfl⟩ := (hS b).mp ((mem_filter_univ b).mp hb)
  rw [show i = j from Fin.ext (by omega)]

/-- The setting of Section 5: every leaf of a tree of order `n ≥ 3` is adjacent to a spine
vertex. -/
theorem exists_adj_spine (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) {v : Fin k → V} (hv : IsSpine T v)
    {w : V} (hw : T.degree w = 1) : ∃ i, T.Adj w (v i) := by
  have hn := three_le_card_of_isSpine hk hv
  obtain ⟨-, hS, -⟩ := hv
  obtain ⟨x, hx⟩ : (T.neighborFinset w).Nonempty :=
    card_pos.mp (by rw [card_neighborFinset_eq_degree, hw]; omega)
  have hwx := (mem_neighborFinset T w x).mp hx
  have h2 : 2 ≤ T.degree x := by
    have := one_le_degree hT (by omega) x
    by_contra h
    exact not_adj_of_degree_eq_one hT hn hw (by omega) hwx
  obtain ⟨i, rfl⟩ := (hS x).mp h2
  exact ⟨i, hwx⟩

/-! ### Corollary 5.2 -/

/-- The degree `d_i` of the `i`-th spine vertex of `T_{k,p}` (`1 ≤ i ≤ k`): the two ends of the
spine have degree `p + 1`, the interior spine vertices degree `p + 2`. -/
def tkpDeg (k p i : ℕ) : ℤ := if i = 1 ∨ i = k then (p : ℤ) + 1 else p + 2

theorem tkpDeg_end {k p i : ℕ} (h : i = 1 ∨ i = k) : tkpDeg k p i = p + 1 := ite_eq_left h

theorem tkpDeg_mid {k p i : ℕ} (h1 : 1 < i) (h2 : i < k) : tkpDeg k p i = p + 2 :=
  ite_eq_right (by omega)

/-- The degrees in `T_{k,p}`. -/
theorem degree_spine_of_leaves (hT : T.IsTree) {k p : ℕ} (hk : 2 ≤ k) {v : Fin k → V}
    (hv : IsSpine T v) (hleaf : ∀ i, #{x ∈ T.neighborFinset (v i) | T.degree x = 1} = p)
    (i : ℕ) (hi : i < k) : tkpDeg k p (i + 1) = T.degree (v ⟨i, hi⟩) := by
  classical
  obtain ⟨hinj, -, -⟩ := id hv
  have hsplit := degree_eq_card_add_card hT (three_le_card_of_isSpine (by omega) hv) (v ⟨i, hi⟩)
  rw [neighborFinset_filter_spine hv, card_image_of_injective _ hinj, card_filter_adjIdx,
    hleaf] at hsplit
  rw [hsplit, tkpDeg, Fin.val_mk]
  split_ifs <;> omega

/-- `∑_{i=1}^{k} d_i = 2(p + 1) + (k - 2)(p + 2)` for `T_{k,p}`. -/
theorem sum_tkpDeg (m p : ℕ) :
    ∑ i ∈ Icc 1 (m + 2), tkpDeg (m + 2) p i = 2 * ((p : ℤ) + 1) + m * ((p : ℤ) + 2) := by
  have hmid : ∀ i ∈ range m, tkpDeg (m + 2) p (i + 1 + 1) = p + 2 := fun i hi =>
    tkpDeg_mid (by omega) (by have := mem_range.mp hi; omega)
  rw [sum_Icc_ends, sum_congr rfl hmid, sum_const, card_range, nsmul_eq_mul,
    tkpDeg_end (Or.inl rfl), tkpDeg_end (Or.inr rfl)]
  ring

/-- The number of vertices of `T_{k,p}` is `n = k (p + 1)`. -/
theorem card_eq_of_leaves (hT : T.IsTree) {k p : ℕ} (hk : 2 ≤ k) {v : Fin k → V}
    (hv : IsSpine T v) (hleaf : ∀ i, #{x ∈ T.neighborFinset (v i) | T.degree x = 1} = p) :
    Fintype.card V = k * (p + 1) := by
  classical
  have hn := three_le_card_of_isSpine (by omega) hv
  obtain ⟨hinj, hS, -⟩ := id hv
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hpt : ∀ w, (T.degree w : ℤ) =
      (if 2 ≤ T.degree w then (T.degree w : ℤ) else 0) + (if T.degree w < 2 then 1 else 0) := by
    intro w
    have := one_le_degree hT (by omega) w
    split_ifs <;> omega
  have hsum := sum_degree_int_eq hT
  rw [sum_congr rfl fun w _ => hpt w, sum_add_distrib, sum_boole,
    sum_eq_sum_spine hv _ fun w hw => ite_eq_right (by omega)] at hsum
  have hspine : ∑ i : Fin (m + 2), (if 2 ≤ T.degree (v i) then (T.degree (v i) : ℤ) else 0) =
      ∑ i ∈ Icc 1 (m + 2), tkpDeg (m + 2) p i := by
    rw [sum_Icc_one, ← Fin.sum_univ_eq_sum_range (fun i => tkpDeg (m + 2) p (i + 1))]
    refine sum_congr rfl fun i _ => ?_
    rw [ite_eq_left ((hS _).mpr ⟨i, rfl⟩)]
    exact (degree_spine_of_leaves hT hk hv hleaf i i.isLt).symm
  rw [hspine, sum_tkpDeg] at hsum
  have hcard := card_filter_add_card_filter_not (s := univ) (fun w => 2 ≤ T.degree w)
  have himg : ({w | 2 ≤ T.degree w} : Finset V) = univ.image v := by
    ext w
    rw [mem_filter_univ, mem_image]
    constructor
    · intro hw
      obtain ⟨i, rfl⟩ := (hS w).mp hw
      exact ⟨i, mem_univ i, rfl⟩
    · rintro ⟨i, -, rfl⟩
      exact (hS _).mpr ⟨i, rfl⟩
  have hfn : ({w | ¬ 2 ≤ T.degree w} : Finset V) = ({w | T.degree w < 2} : Finset V) :=
    filter_congr fun w _ => not_le
  rw [himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hfn, card_univ] at hcard
  have hc : (m : ℤ) + 2 + (#({w | T.degree w < 2} : Finset V) : ℤ) = Fintype.card V := by
    exact_mod_cast hcard
  have h : (Fintype.card V : ℤ) = ((m : ℤ) + 2) * ((p : ℤ) + 1) := by linarith
  exact_mod_cast h

/-- The spine part of `σ(T_{k,p})` for `k ≥ 3`: only the two end pairs contribute. -/
theorem sum_pairs_tkpDeg (m p : ℕ) :
    ∑ i ∈ Icc 1 (m + 2), (tkpDeg (m + 3) p i - tkpDeg (m + 3) p (i + 1)) ^ 2 = 2 := by
  have hmid : ∀ i ∈ range m,
      (tkpDeg (m + 3) p (i + 1 + 1) - tkpDeg (m + 3) p (i + 1 + 1 + 1)) ^ 2 = 0 := fun i hi => by
    have := mem_range.mp hi
    rw [tkpDeg_mid (by omega) (by omega), tkpDeg_mid (by omega) (by omega)]
    ring
  rw [sum_Icc_ends, sum_congr rfl hmid, sum_const_zero,
    tkpDeg_end (k := m + 3) (p := p) (i := 1) (Or.inl rfl),
    tkpDeg_mid (k := m + 3) (p := p) (i := 1 + 1) (by omega) (by omega),
    tkpDeg_mid (k := m + 3) (p := p) (i := m + 2) (by omega) (by omega),
    tkpDeg_end (k := m + 3) (p := p) (i := m + 2 + 1) (Or.inr (by omega))]
  ring

/-- The interior part `∑_{i=2}^{k-1} (d_i - 2)(d_i - 1)²` of `σ(T_{k,p})`. -/
theorem sum_interior_tkpDeg {k : ℕ} (p : ℕ) (hk : 2 ≤ k) :
    ∑ i ∈ Icc 2 (k - 1), (tkpDeg k p i - 2) * (tkpDeg k p i - 1) ^ 2 =
      ((k : ℤ) - 2) * p * (p + 1) ^ 2 := by
  have hmid : ∀ i ∈ Icc 2 (k - 1), (tkpDeg k p i - 2) * (tkpDeg k p i - 1) ^ 2 =
      (p : ℤ) * (p + 1) ^ 2 := fun i hi => by
    obtain ⟨h1, h2⟩ := mem_Icc.mp hi
    rw [tkpDeg_mid (by omega) (by omega)]
    ring
  rw [sum_congr rfl hmid, sum_const, Nat.card_Icc, nsmul_eq_mul,
    show k - 1 + 1 - 2 = k - 2 by omega, Nat.cast_sub hk, Nat.cast_ofNat]
  ring

/-- **Corollary 5.2.** Let `T_{k,p}` be the caterpillar with `k ≥ 2` spine vertices, each
carrying exactly `p` pendant leaves. Then `n = k(p + 1)`,
`σ(T_{k,p}) = 2p³` for `k = 2` and `σ(T_{k,p}) = 2 + 2p³ + (k - 2) p (p + 1)²` for `k ≥ 3`
(Eq. (17)), and `σ_red(T_{k,p}) = 2(p + 1)p² + (k - 2)(p + 2)(p + 1)²` (Eq. (18)). -/
theorem corollary_5_2 (hc : IsCaterpillar T) {k p : ℕ} (hk : 2 ≤ k) {v : Fin k → V}
    (hv : IsSpine T v) (hleaf : ∀ i, #{x ∈ T.neighborFinset (v i) | T.degree x = 1} = p) :
    Fintype.card V = k * (p + 1) ∧
      sigma T = (if k = 2 then 2 * (p : ℤ) ^ 3
        else 2 + 2 * (p : ℤ) ^ 3 + ((k : ℤ) - 2) * p * (p + 1) ^ 2) ∧
      sigmaRed T = 2 * ((p : ℤ) + 1) * p ^ 2 + ((k : ℤ) - 2) * (p + 2) * (p + 1) ^ 2 := by
  obtain ⟨hT, -⟩ := id hc
  obtain ⟨hσ, hred⟩ := proposition_5_1 hc hk hv _ (degree_spine_of_leaves hT hk hv hleaf)
  refine ⟨card_eq_of_leaves hT hk hv hleaf, ?_, ?_⟩
  · rw [hσ, sum_interior_tkpDeg p hk, tkpDeg_end (Or.inl rfl), tkpDeg_end (Or.inr rfl)]
    rcases Nat.lt_or_ge k 3 with h3 | h3
    · obtain rfl : k = 2 := by omega
      rw [ite_eq_left rfl, show 2 - 1 = 1 from rfl, Icc_self, sum_singleton,
        tkpDeg_end (k := 2) (p := p) (i := 1) (Or.inl rfl),
        tkpDeg_end (k := 2) (p := p) (i := 1 + 1) (Or.inr rfl), Nat.cast_ofNat]
      ring
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      rw [ite_eq_right (by omega : ¬ m + 3 = 2), show m + 3 - 1 = m + 2 by omega,
        sum_pairs_tkpDeg]
      ring
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hmid : ∀ i ∈ range m, tkpDeg (m + 2) p (i + 1 + 1) *
        (tkpDeg (m + 2) p (i + 1 + 1) - 1) ^ 2 = ((p : ℤ) + 2) * (p + 1) ^ 2 := fun i hi => by
      rw [tkpDeg_mid (by omega) (by have := mem_range.mp hi; omega)]
      ring
    rw [hred, sum_Icc_ends, sum_congr rfl hmid, sum_const, card_range, nsmul_eq_mul,
      tkpDeg_end (Or.inl rfl), tkpDeg_end (Or.inr rfl), Nat.cast_add, Nat.cast_ofNat]
    ring

end Papers.arxiv_2612_31391
