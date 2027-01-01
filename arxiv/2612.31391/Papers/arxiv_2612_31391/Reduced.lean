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
import Papers.arxiv_2612_31391.Structure
import Papers.arxiv_2612_31391.Spider

/-!
# Section 3: the reduced Sigma index

* `theorem_3_1`: Theorem 3.1, `2(n - 2) ≤ σ_red(T) ≤ (n - 1)(n - 2)²` (Eq. (9)), with equality
  exactly for the path and for the star;
* `theorem_3_2`: Theorem 3.2, the bounds of Eq. (11) in terms of the order and the maximum
  degree, with both equality characterizations;
* `theorem_3_2_bounds_eq_iff`, `theorem_3_2_bounds_pathGraph_four`: the two bounds of Eq. (11)
  coincide if and only if `Δ = n - 1` or `Δ = n - 2`; the path `P₄` (with `Δ = n - 2`) shows that
  the paper's remark "the two bounds coincide exactly when `Δ = n - 1`" misses a case.

The upper bounds use the superadditivity of `x ↦ x³ + x²` on `ℕ` (`sum_cube_add_sq_le`), which
is the case `p ∈ {2, 3}` of the second part of Lemma 2.2 used in the paper, together with its
equality case (`sum_cube_add_sq_eq_iff`).
-/

public section

namespace Papers.arxiv_2612_31391

open SimpleGraph Finset

/-! ### Superadditivity of `x³ + x²` -/

section Superadditivity

variable {ι : Type*}

theorem cube_add_sq_add (a b : ℕ) :
    (a + b) ^ 3 + (a + b) ^ 2 =
      (a ^ 3 + a ^ 2) + (b ^ 3 + b ^ 2) + (3 * a * b * (a + b) + 2 * a * b) := by
  ring

theorem cube_add_sq_add_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (a ^ 3 + a ^ 2) + (b ^ 3 + b ^ 2) < (a + b) ^ 3 + (a + b) ^ 2 := by
  rw [cube_add_sq_add]
  have h2 : 0 < 2 * a * b := Nat.mul_pos (Nat.mul_pos two_pos ha) hb
  exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le h2 (Nat.le_add_left _ _))

/-- `∑ (x_i³ + x_i²) ≤ (∑ x_i)³ + (∑ x_i)²` for natural numbers `x_i`. -/
theorem sum_cube_add_sq_le (s : Finset ι) (x : ι → ℕ) :
    ∑ i ∈ s, (x i ^ 3 + x i ^ 2) ≤ (∑ i ∈ s, x i) ^ 3 + (∑ i ∈ s, x i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, cube_add_sq_add]
    exact (Nat.add_le_add_left ih _).trans (Nat.le_add_right _ _)

/-- Equality holds in `sum_cube_add_sq_le` if and only if at most one `x_i` is nonzero. -/
theorem sum_cube_add_sq_eq_iff (s : Finset ι) (x : ι → ℕ) :
    ∑ i ∈ s, (x i ^ 3 + x i ^ 2) = (∑ i ∈ s, x i) ^ 3 + (∑ i ∈ s, x i) ^ 2 ↔
      #{i ∈ s | x i ≠ 0} ≤ 1 := by
  classical
  constructor
  · intro h
    by_contra hc
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (not_le.mp hc)
    rw [mem_filter] at hi hj
    obtain ⟨his, hxi⟩ := hi
    obtain ⟨hjs, hxj⟩ := hj
    have hjr : j ∈ s.erase i := mem_erase.mpr ⟨fun e => hij e.symm, hjs⟩
    have hB : x j ≤ ∑ k ∈ s.erase i, x k := single_le_sum (fun _ _ => Nat.zero_le _) hjr
    have hle := sum_cube_add_sq_le (s.erase i) x
    have hlt := cube_add_sq_add_lt (a := x i) (b := ∑ k ∈ s.erase i, x k)
      (Nat.pos_of_ne_zero hxi) (by omega)
    have e1 : (x i ^ 3 + x i ^ 2) + ∑ k ∈ s.erase i, (x k ^ 3 + x k ^ 2) =
        ∑ k ∈ s, (x k ^ 3 + x k ^ 2) := add_sum_erase s (fun k => x k ^ 3 + x k ^ 2) his
    have e2 : x i + ∑ k ∈ s.erase i, x k = ∑ k ∈ s, x k := add_sum_erase s x his
    rw [← e1, ← e2] at h
    omega
  · intro h
    by_cases hex : ∃ i ∈ s, x i ≠ 0
    · obtain ⟨i, his, hxi⟩ := hex
      have hz : ∀ j ∈ s, j ≠ i → x j = 0 := fun j hjs hji => by
        by_contra hxj
        exact hji (card_le_one.mp h j (mem_filter.mpr ⟨hjs, hxj⟩) i (mem_filter.mpr ⟨his, hxi⟩))
      have e1 : ∑ j ∈ s, (x j ^ 3 + x j ^ 2) = x i ^ 3 + x i ^ 2 :=
        sum_eq_single_of_mem i his fun j hjs hji => by simp [hz j hjs hji]
      have e2 : ∑ j ∈ s, x j = x i := sum_eq_single_of_mem i his hz
      rw [e1, e2]
    · have hz : ∀ j ∈ s, x j = 0 := fun j hjs => by
        by_contra hxj
        exact hex ⟨j, hjs, hxj⟩
      have e1 : ∑ j ∈ s, (x j ^ 3 + x j ^ 2) = 0 :=
        sum_eq_zero fun j hjs => by simp [hz j hjs]
      rw [e1, sum_eq_zero hz]
      rfl

end Superadditivity

/-! ### Degree sums in trees -/

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

theorem degree_mul_sq_eq (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) (v : V) :
    (T.degree v : ℤ) * ((T.degree v : ℤ) - 1) ^ 2 =
      (((T.degree v - 1) ^ 3 + (T.degree v - 1) ^ 2 : ℕ) : ℤ) := by
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (one_le_degree hT hn v),
    Nat.cast_one]
  ring

theorem sum_pred_degree (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    ((∑ v, (T.degree v - 1) : ℕ) : ℤ) = Fintype.card V - 2 := by
  have h : ∀ v, ((T.degree v - 1 : ℕ) : ℤ) = (T.degree v : ℤ) - 1 := fun v => by
    have := one_le_degree hT hn v
    omega
  rw [Nat.cast_sum, sum_congr rfl fun v _ => h v, sum_sub_distrib, sum_degree_int_eq hT,
    sum_const, card_univ, nsmul_eq_mul, mul_one]
  ring

theorem sum_two_mul_pred_degree (hT : T.IsTree) :
    ∑ v, 2 * ((T.degree v : ℤ) - 1) = 2 * ((Fintype.card V : ℤ) - 2) := by
  rw [← mul_sum, sum_sub_distrib, sum_degree_int_eq hT, sum_const, card_univ, nsmul_eq_mul,
    mul_one]
  ring

/-! ### Theorem 3.1 -/

/-- The inequality of the first part of Lemma 2.2. -/
theorem lemma_2_2_le (d : ℤ) (hd : 1 ≤ d) : 2 * (d - 1) ≤ d * (d - 1) ^ 2 := by
  obtain ⟨h, -⟩ := lemma_2_2_int d hd
  exact h

/-- The equality case of the first part of Lemma 2.2. -/
theorem lemma_2_2_eq_iff (d : ℤ) (hd : 1 ≤ d) :
    d * (d - 1) ^ 2 = 2 * (d - 1) ↔ d = 1 ∨ d = 2 := by
  obtain ⟨-, h⟩ := lemma_2_2_int d hd
  exact h

/-- The lower bound of Theorem 3.1 and its equality case in terms of degrees. -/
theorem sigmaRed_lower (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    2 * ((Fintype.card V : ℤ) - 2) ≤ sigmaRed T ∧
      (sigmaRed T = 2 * ((Fintype.card V : ℤ) - 2) ↔ ∀ v, T.degree v ≤ 2) := by
  have hd : ∀ v, 1 ≤ (T.degree v : ℤ) := fun v => by
    have := one_le_degree hT hn v
    omega
  have hle : ∀ v ∈ (univ : Finset V),
      2 * ((T.degree v : ℤ) - 1) ≤ (T.degree v : ℤ) * ((T.degree v : ℤ) - 1) ^ 2 :=
    fun v _ => lemma_2_2_le _ (hd v)
  rw [sigmaRed_eq_sum T, ← sum_two_mul_pred_degree hT]
  refine ⟨sum_le_sum hle, ?_⟩
  rw [eq_comm, sum_eq_sum_iff_of_le hle]
  refine ⟨fun h v => ?_, fun h v _ => ?_⟩
  · have := (lemma_2_2_eq_iff _ (hd v)).mp (h v (mem_univ v)).symm
    omega
  · have h1 := hd v
    have h2 := h v
    exact ((lemma_2_2_eq_iff _ (hd v)).mpr (by omega)).symm

/-- The upper bound of Theorem 3.1 and its equality case in terms of degrees. -/
theorem sigmaRed_upper (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    sigmaRed T ≤ ((Fintype.card V : ℤ) - 1) * ((Fintype.card V : ℤ) - 2) ^ 2 ∧
      (sigmaRed T = ((Fintype.card V : ℤ) - 1) * ((Fintype.card V : ℤ) - 2) ^ 2 ↔
        #{v | 2 ≤ T.degree v} ≤ 1) := by
  have hg : ((Fintype.card V : ℤ) - 1) * ((Fintype.card V : ℤ) - 2) ^ 2 =
      (((∑ v, (T.degree v - 1)) ^ 3 + (∑ v, (T.degree v - 1)) ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, sum_pred_degree hT hn]
    ring
  have hf : ({v | T.degree v - 1 ≠ 0} : Finset V) = ({v | 2 ≤ T.degree v} : Finset V) :=
    filter_congr fun v _ => by
      have := one_le_degree hT hn v
      constructor <;> intro h <;> omega
  rw [sigmaRed_eq_sum T, sum_congr rfl fun v _ => degree_mul_sq_eq hT hn v, ← Nat.cast_sum, hg,
    Nat.cast_le, Nat.cast_inj, ← hf]
  exact ⟨sum_cube_add_sq_le _ _, sum_cube_add_sq_eq_iff _ _⟩

/-- **Theorem 3.1.** Let `T` be a tree of order `n ≥ 3`. Then
`2(n - 2) ≤ σ_red(T) ≤ (n - 1)(n - 2)²` (Eq. (9)); the left equality holds if and only if `T`
is the path `P_n`, and the right equality holds if and only if `T` is the star `S_n`. -/
theorem theorem_3_1 (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    2 * ((Fintype.card V : ℤ) - 2) ≤ sigmaRed T ∧
      sigmaRed T ≤ ((Fintype.card V : ℤ) - 1) * ((Fintype.card V : ℤ) - 2) ^ 2 ∧
      (sigmaRed T = 2 * ((Fintype.card V : ℤ) - 2) ↔ IsPathGraph T) ∧
      (sigmaRed T = ((Fintype.card V : ℤ) - 1) * ((Fintype.card V : ℤ) - 2) ^ 2 ↔
        IsStarGraph T) := by
  obtain ⟨hl, hle⟩ := sigmaRed_lower hT (by omega)
  obtain ⟨hu, hue⟩ := sigmaRed_upper hT (by omega)
  exact ⟨hl, hu, hle.trans (isPathGraph_iff hT (by omega)).symm,
    hue.trans (isStarGraph_iff hT).symm⟩

/-! ### Theorem 3.2 -/

theorem two_le_maxDegree (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) : 2 ≤ T.maxDegree := by
  obtain ⟨v, hv⟩ := exists_two_le_degree hT hn
  exact hv.trans (T.degree_le_maxDegree v)

theorem sigmaRed_eq_add_sum_erase [DecidableEq V] (v : V) :
    sigmaRed T = (T.degree v : ℤ) * ((T.degree v : ℤ) - 1) ^ 2 +
      ∑ w ∈ univ.erase v, (T.degree w : ℤ) * ((T.degree w : ℤ) - 1) ^ 2 := by
  rw [sigmaRed_eq_sum T]
  exact (add_sum_erase _ (fun w => (T.degree w : ℤ) * ((T.degree w : ℤ) - 1) ^ 2)
    (mem_univ v)).symm

/-- For a vertex `v` of maximum degree, all other vertices have degree at most two if and only if
at most one vertex has degree greater than two. -/
theorem forall_ne_degree_le_two_iff {v : V} (hv : T.maxDegree = T.degree v) :
    (∀ w, w ≠ v → T.degree w ≤ 2) ↔ #{w | 2 < T.degree w} ≤ 1 := by
  constructor
  · intro h
    refine card_le_one.mpr fun a ha b hb => ?_
    rw [mem_filter_univ] at ha hb
    have ha' : a = v := by
      by_contra hav
      have := h a hav
      omega
    have hb' : b = v := by
      by_contra hbv
      have := h b hbv
      omega
    rw [ha', hb']
  · intro h w hwv
    by_contra hw
    have hvw : T.degree w ≤ T.degree v := by
      rw [← hv]
      exact T.degree_le_maxDegree w
    exact hwv (card_le_one.mp h w ((mem_filter_univ w).mpr (by omega)) v
      ((mem_filter_univ v).mpr (by omega)))

/-- The lower bound of Theorem 3.2 for a vertex `v` of maximum degree, with its equality case in
terms of degrees. -/
theorem sigmaRed_lower_delta (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) (v : V) :
    (T.degree v : ℤ) * ((T.degree v : ℤ) - 1) ^ 2 +
        2 * ((Fintype.card V : ℤ) - 1 - T.degree v) ≤ sigmaRed T ∧
      (sigmaRed T = (T.degree v : ℤ) * ((T.degree v : ℤ) - 1) ^ 2 +
        2 * ((Fintype.card V : ℤ) - 1 - T.degree v) ↔ ∀ w, w ≠ v → T.degree w ≤ 2) := by
  classical
  have hd : ∀ w, 1 ≤ (T.degree w : ℤ) := fun w => by
    have := one_le_degree hT hn w
    omega
  have hle : ∀ w ∈ univ.erase v,
      2 * ((T.degree w : ℤ) - 1) ≤ (T.degree w : ℤ) * ((T.degree w : ℤ) - 1) ^ 2 :=
    fun w _ => lemma_2_2_le _ (hd w)
  have e : 2 * ((T.degree v : ℤ) - 1) + ∑ w ∈ univ.erase v, 2 * ((T.degree w : ℤ) - 1) =
      ∑ w, 2 * ((T.degree w : ℤ) - 1) :=
    add_sum_erase _ (fun w => 2 * ((T.degree w : ℤ) - 1)) (mem_univ v)
  have hsum : ∑ w ∈ univ.erase v, 2 * ((T.degree w : ℤ) - 1) =
      2 * ((Fintype.card V : ℤ) - 1 - T.degree v) := by
    rw [sum_two_mul_pred_degree hT] at e
    linarith
  rw [sigmaRed_eq_add_sum_erase v, ← hsum]
  refine ⟨add_le_add_right (sum_le_sum hle) _, ?_⟩
  rw [add_right_inj, eq_comm, sum_eq_sum_iff_of_le hle]
  refine ⟨fun h w hw => ?_, fun h w hw => ?_⟩
  · have := (lemma_2_2_eq_iff _ (hd w)).mp (h w (mem_erase.mpr ⟨hw, mem_univ w⟩)).symm
    omega
  · have h1 := hd w
    have h2 := h w (mem_erase.mp hw).1
    exact ((lemma_2_2_eq_iff _ (hd w)).mpr (by omega)).symm

/-- The upper bound of Theorem 3.2 for a vertex `v` of maximum degree, with its equality case in
terms of degrees. -/
theorem sigmaRed_upper_delta [DecidableEq V] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) (v : V) :
    sigmaRed T ≤ (T.degree v : ℤ) * ((T.degree v : ℤ) - 1) ^ 2 +
        ((Fintype.card V : ℤ) - T.degree v - 1) ^ 3 +
        ((Fintype.card V : ℤ) - T.degree v - 1) ^ 2 ∧
      (sigmaRed T = (T.degree v : ℤ) * ((T.degree v : ℤ) - 1) ^ 2 +
          ((Fintype.card V : ℤ) - T.degree v - 1) ^ 3 +
          ((Fintype.card V : ℤ) - T.degree v - 1) ^ 2 ↔
        #{w ∈ univ.erase v | 2 ≤ T.degree w} ≤ 1) := by
  have e : (T.degree v - 1) + ∑ w ∈ univ.erase v, (T.degree w - 1) = ∑ w, (T.degree w - 1) :=
    add_sum_erase _ (fun w => T.degree w - 1) (mem_univ v)
  have hs := sum_pred_degree hT hn
  rw [← e, Nat.cast_add] at hs
  have h1 := one_le_degree hT hn v
  have hg : ((Fintype.card V : ℤ) - T.degree v - 1) ^ 3 +
      ((Fintype.card V : ℤ) - T.degree v - 1) ^ 2 =
      (((∑ w ∈ univ.erase v, (T.degree w - 1)) ^ 3 +
        (∑ w ∈ univ.erase v, (T.degree w - 1)) ^ 2 : ℕ) : ℤ) := by
    have hc : ((∑ w ∈ univ.erase v, (T.degree w - 1) : ℕ) : ℤ) =
        (Fintype.card V : ℤ) - T.degree v - 1 := by
      omega
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, hc]
  have hf : ({w ∈ univ.erase v | T.degree w - 1 ≠ 0} : Finset V) =
      {w ∈ univ.erase v | 2 ≤ T.degree w} :=
    filter_congr fun w _ => by
      have := one_le_degree hT hn w
      constructor <;> intro h <;> omega
  rw [sigmaRed_eq_add_sum_erase v, add_assoc, hg,
    sum_congr rfl fun w _ => degree_mul_sq_eq hT hn w, ← Nat.cast_sum, add_le_add_iff_left,
    add_right_inj, Nat.cast_le, Nat.cast_inj, ← hf]
  exact ⟨sum_cube_add_sq_le _ _, sum_cube_add_sq_eq_iff _ _⟩

/-- At most two vertices have degree at least two if and only if, for a vertex `v` of degree at
least two, at most one other vertex has degree at least two. -/
theorem card_two_le_erase_iff [DecidableEq V] {v : V} (hv : 2 ≤ T.degree v) :
    #{w ∈ univ.erase v | 2 ≤ T.degree w} ≤ 1 ↔ #{w | 2 ≤ T.degree w} ≤ 2 := by
  have hmem : v ∈ ({w | 2 ≤ T.degree w} : Finset V) := (mem_filter_univ v).mpr hv
  rw [← card_erase_add_one hmem, ← filter_erase]
  omega

/-- A tree has at most two vertices of degree greater than one if and only if it is a star or a
double star. -/
theorem card_one_lt_le_two_iff (hT : T.IsTree) :
    #{v | 1 < T.degree v} ≤ 2 ↔ IsStarGraph T ∨ IsDoubleStar T := by
  have hf : ({v | 1 < T.degree v} : Finset V) = ({v | 2 ≤ T.degree v} : Finset V) :=
    filter_congr fun _ _ => Iff.rfl
  rw [hf, isStarGraph_iff hT]
  constructor
  · intro h
    rcases Nat.lt_or_ge (#{v | 2 ≤ T.degree v}) 2 with h2 | h2
    · exact Or.inl (by omega)
    · exact Or.inr ⟨hT, by omega⟩
  · rintro (h | ⟨-, h⟩) <;> omega

/-- **Theorem 3.2.** Let `T` be a tree of order `n ≥ 3` with maximum degree `Δ`. Then (Eq. (11))
`Δ(Δ - 1)² + 2(n - 1 - Δ) ≤ σ_red(T) ≤ Δ(Δ - 1)² + (n - Δ - 1)³ + (n - Δ - 1)²`.
The left equality holds if and only if `T` has at most one vertex of degree greater than two,
that is, if and only if `T` is a path or a spider. The right equality holds if and only if `T`
has at most two vertices of degree greater than one, that is, if and only if `T` is a star or a
double star. -/
theorem theorem_3_2 (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    (T.maxDegree : ℤ) * ((T.maxDegree : ℤ) - 1) ^ 2 +
        2 * ((Fintype.card V : ℤ) - 1 - T.maxDegree) ≤ sigmaRed T ∧
      sigmaRed T ≤ (T.maxDegree : ℤ) * ((T.maxDegree : ℤ) - 1) ^ 2 +
        ((Fintype.card V : ℤ) - T.maxDegree - 1) ^ 3 +
        ((Fintype.card V : ℤ) - T.maxDegree - 1) ^ 2 ∧
      (sigmaRed T = (T.maxDegree : ℤ) * ((T.maxDegree : ℤ) - 1) ^ 2 +
          2 * ((Fintype.card V : ℤ) - 1 - T.maxDegree) ↔ #{v | 2 < T.degree v} ≤ 1) ∧
      (#{v | 2 < T.degree v} ≤ 1 ↔ IsPathGraph T ∨ IsSpider T) ∧
      (sigmaRed T = (T.maxDegree : ℤ) * ((T.maxDegree : ℤ) - 1) ^ 2 +
          ((Fintype.card V : ℤ) - T.maxDegree - 1) ^ 3 +
          ((Fintype.card V : ℤ) - T.maxDegree - 1) ^ 2 ↔ #{v | 1 < T.degree v} ≤ 2) ∧
      (#{v | 1 < T.degree v} ≤ 2 ↔ IsStarGraph T ∨ IsDoubleStar T) := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨v, hv⟩ := T.exists_maximal_degree_vertex
  have h2 : 2 ≤ T.degree v := hv ▸ two_le_maxDegree hT hn
  obtain ⟨hl, hle⟩ := sigmaRed_lower_delta hT (by omega) v
  obtain ⟨hu, hue⟩ := sigmaRed_upper_delta hT (by omega) v
  have hf : ({w | 1 < T.degree w} : Finset V) = ({w | 2 ≤ T.degree w} : Finset V) :=
    filter_congr fun _ _ => Iff.rfl
  rw [hv]
  exact ⟨hl, hu, hle.trans (forall_ne_degree_le_two_iff hv), card_two_lt_le_one_iff hT hn,
    hue.trans ((card_two_le_erase_iff h2).trans (by rw [hf])), card_one_lt_le_two_iff hT⟩

/-! ### The remark after Theorem 3.2 -/

/-- The two bounds of Eq. (11) coincide if and only if `Δ = n - 1` or `Δ = n - 2`.
(The paper states "exactly when `Δ = n - 1`"; see `theorem_3_2_bounds_pathGraph_four`.) -/
theorem theorem_3_2_bounds_eq_iff (hT : T.IsTree) :
    (T.maxDegree : ℤ) * ((T.maxDegree : ℤ) - 1) ^ 2 +
        2 * ((Fintype.card V : ℤ) - 1 - T.maxDegree) =
      (T.maxDegree : ℤ) * ((T.maxDegree : ℤ) - 1) ^ 2 +
        ((Fintype.card V : ℤ) - T.maxDegree - 1) ^ 3 +
        ((Fintype.card V : ℤ) - T.maxDegree - 1) ^ 2 ↔
      T.maxDegree + 1 = Fintype.card V ∨ T.maxDegree + 2 = Fintype.card V := by
  have : Nonempty V := hT.connected.nonempty
  have hlt := T.maxDegree_lt_card_verts
  constructor
  · intro h
    have h' : ((Fintype.card V : ℤ) - T.maxDegree - 1) *
        ((Fintype.card V : ℤ) - T.maxDegree - 1 - 1) *
        ((Fintype.card V : ℤ) - T.maxDegree - 1 + 2) = 0 := by
      linear_combination (-1 : ℤ) * h
    rcases mul_eq_zero.mp h' with h1 | h1
    · rcases mul_eq_zero.mp h1 with h3 | h3 <;> omega
    · omega
  · rintro (h | h)
    · have hs : (Fintype.card V : ℤ) - T.maxDegree - 1 = 0 := by omega
      linear_combination (-((Fintype.card V : ℤ) - T.maxDegree - 1 - 1) *
        ((Fintype.card V : ℤ) - T.maxDegree - 1 + 2)) * hs
    · have hs : (Fintype.card V : ℤ) - T.maxDegree - 1 = 1 := by omega
      linear_combination (-((Fintype.card V : ℤ) - T.maxDegree - 1) *
        ((Fintype.card V : ℤ) - T.maxDegree - 1 + 2)) * hs

/-- The path `P₄` is a tree of order `4` with `Δ = 2 ≠ n - 1` for which both bounds of
Eq. (11) equal `σ_red(P₄) = 4`. -/
theorem theorem_3_2_bounds_pathGraph_four :
    (pathGraph 4).IsTree ∧ (pathGraph 4).maxDegree = 2 ∧ sigmaRed (pathGraph 4) = 4 ∧
      (2 : ℤ) * (2 - 1) ^ 2 + 2 * (4 - 1 - 2) = 4 ∧
      (2 : ℤ) * (2 - 1) ^ 2 + (4 - 2 - 1) ^ 3 + (4 - 2 - 1) ^ 2 = 4 :=
  ⟨isTree_pathGraph.mpr (by norm_num), by decide, by decide, by norm_num, by norm_num⟩

end Papers.arxiv_2612_31391
