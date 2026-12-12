module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinping Su, "Every finite p-group is a
   Cerny group", arXiv:2612.02492 (v1), https://arxiv.org/abs/2612.02492. Original paper
   copyright (c) 2026 Xinping Su, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2612_02492.Basic
import Papers.arxiv_2612_02492.Pencil
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The full-cycle case (Dubuc's estimate for circular automata)

In the proof of Theorem 1 of `arXiv:2612.02492v1`, when some generator `a ∈ A` has order
`n = |G|`, the automaton is circular and the paper invokes Dubuc's theorem. This module proves
the extension estimate used there directly: if a letter acts as left multiplication by an
element `g₀` of order `n`, then every nonempty proper `S ⊆ G` has a word `w` of length at most
`n` with `|w⁻¹(S)| > |S|` (`exists_circular_extension`).

The proof works on `ℚ^G` modulo constants, in the coordinates `v(x) - v(1)` for `x ≠ 1`. In
these coordinates the letter of `g₀` has characteristic polynomial `1 + X + ⋯ + X^{n-1}`
(`charpoly_red`), the counting function `u ↦ |u⁻¹(S)|` has linearly realized first differences,
and prepending the letter of `g₀` does not change it; the escape lemma `exists_escape` then gives
the word.
-/

public section

namespace Papers.arxiv_2612_02492

open Polynomial Matrix

variable {G : Type*} [Group G]

/-- The reduced coordinates `v(x) - v(1)`, `x ≠ 1`, of a vector `v : G → ℚ`. -/
private def anchor (v : G → ℚ) : {x : G // x ≠ 1} → ℚ := fun i => v i.val - v 1

private theorem anchor_apply (v : G → ℚ) (i : {x : G // x ≠ 1}) :
    anchor v i = v i.val - v 1 := rfl

variable [DecidableEq G]

/-- The matrix of `v ↦ v ∘ f` in the reduced coordinates. -/
private def red (f : G → G) : Matrix {x : G // x ≠ 1} {x : G // x ≠ 1} ℚ :=
  fun i j => (if f i.val = j.val then 1 else 0) - (if f 1 = j.val then 1 else 0)

/-- The indicator vector of a finite set. -/
private def indS (S : Finset G) (z : G) : ℚ := if z ∈ S then 1 else 0

omit [Group G] in
private theorem indS_singleton (y z : G) : indS {y} z = if z = y then 1 else 0 := by
  rw [indS]
  exact if_congr Finset.mem_singleton rfl rfl

variable [Fintype G]

/-- The row vector with `xv f ⬝ anchor V = ∑_x V (f x) - ∑_x V x`. -/
private def xv (f : G → G) : {x : G // x ≠ 1} → ℚ :=
  fun j => ∑ x, ((if f x = j.val then 1 else 0) - (if x = j.val then 1 else 0))

private theorem mulVec_apply' {ι : Type*} [Fintype ι] (M : Matrix ι ι ℚ) (v : ι → ℚ) (i : ι) :
    (M *ᵥ v) i = ∑ j, M i j * v j := rfl

private theorem card_pt : Fintype.card {x : G // x ≠ 1} + 1 = Fintype.card G := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  exact Nat.sub_add_cancel Fintype.card_pos

private theorem sum_ne_one (h : G → ℚ) (h1 : h 1 = 0) :
    ∑ j : {x : G // x ≠ 1}, h j.val = ∑ x, h x := by
  rw [← Finset.sum_subtype (Finset.univ.erase 1)
    (fun x => Finset.mem_erase.trans (and_iff_left (Finset.mem_univ x))) h,
    Finset.sum_erase _ h1]

omit [Group G] in
private theorem sum_ind_sub (a b : G) (g : G → ℚ) :
    ∑ x, ((if a = x then (1 : ℚ) else 0) - (if b = x then 1 else 0)) * g x = g a - g b := by
  simp [sub_mul, Finset.sum_sub_distrib]

private theorem red_mulVec (f : G → G) (v : G → ℚ) : red f *ᵥ anchor v = anchor (v ∘ f) := by
  funext i
  have h1 := sum_ne_one (fun x => ((if f i.val = x then (1 : ℚ) else 0) -
    (if f 1 = x then 1 else 0)) * (v x - v 1)) (by rw [sub_self, mul_zero])
  have h2 := sum_ind_sub (f i.val) (f 1) (fun x => v x - v 1)
  rw [mulVec_apply', anchor_apply, Function.comp_apply, Function.comp_apply]
  exact (h1.trans h2).trans (sub_sub_sub_cancel_right _ _ _)

private theorem dot_anchor (f : G → G) (V : G → ℚ) :
    xv f ⬝ᵥ anchor V = ∑ x, V (f x) - ∑ x, V x := by
  have h1 := sum_ne_one (fun y => (∑ x, ((if f x = y then (1 : ℚ) else 0) -
    (if x = y then 1 else 0))) * (V y - V 1)) (by rw [sub_self, mul_zero])
  rw [dotProduct, ← Finset.sum_sub_distrib]
  refine h1.trans ?_
  rw [Finset.sum_congr rfl fun y _ => Finset.sum_mul _ _ _, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ =>
    (sum_ind_sub (f x) x (fun y => V y - V 1)).trans (sub_sub_sub_cancel_right _ _ _)

/-! ### The characteristic polynomial of a full cycle -/

private theorem red_pow_mulVec (g0 : G) (v : G → ℚ) (m : ℕ) :
    red (g0 * ·) ^ m *ᵥ anchor v = anchor (fun z => v (g0 ^ m * z)) := by
  induction m with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    simp only [pow_zero, one_mul]
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, red_mulVec]
    simp only [Function.comp_def, pow_succ, mul_assoc]

omit [DecidableEq G] in
private theorem pow_eq_pow_iff {g0 : G} (hord : orderOf g0 = Fintype.card G) {i j : ℕ}
    (hi : i < Fintype.card G) (hj : j < Fintype.card G) : g0 ^ i = g0 ^ j ↔ i = j :=
  ⟨fun h => pow_injOn_Iio_orderOf (by rwa [Set.mem_Iio, hord]) (by rwa [Set.mem_Iio, hord]) h,
    fun h => congrArg (g0 ^ ·) h⟩

omit [DecidableEq G] in
private theorem sum_range_pow_mul {g0 : G} (hord : orderOf g0 = Fintype.card G) (v : G → ℚ)
    (z : G) : ∑ i ∈ Finset.range (Fintype.card G), v (g0 ^ i * z) = ∑ x, v x := by
  classical
  have hinj : Set.InjOn (fun i => g0 ^ i * z) (Finset.range (Fintype.card G)) :=
    fun i hi j hj hij => (pow_eq_pow_iff hord (Finset.mem_range.mp (Finset.mem_coe.mp hi))
      (Finset.mem_range.mp (Finset.mem_coe.mp hj))).mp (mul_right_cancel hij)
  have himg : (Finset.range (Fintype.card G)).image (fun i => g0 ^ i * z) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, Finset.card_range])
  rw [← himg, Finset.sum_image hinj]

private theorem coeff_geom (n j : ℕ) :
    (∑ i ∈ Finset.range n, (X : ℚ[X]) ^ i).coeff j = if j < n then 1 else 0 := by
  rw [finsetSum_coeff]
  simp [coeff_X_pow]

private theorem aeval_geom_mulVec {g0 : G} (hord : orderOf g0 = Fintype.card G) (v : G → ℚ) :
    aeval (red (g0 * ·)) (∑ i ∈ Finset.range (Fintype.card G), (X : ℚ[X]) ^ i) *ᵥ anchor v
      = 0 := by
  rw [map_sum, Matrix.sum_mulVec]
  funext j
  rw [Finset.sum_apply, Pi.zero_apply]
  calc ∑ i ∈ Finset.range (Fintype.card G), (aeval (red (g0 * ·)) ((X : ℚ[X]) ^ i) *ᵥ
        anchor v) j
      = ∑ i ∈ Finset.range (Fintype.card G), (v (g0 ^ i * j.val) - v (g0 ^ i * 1)) :=
        Finset.sum_congr rfl fun i _ => by rw [aeval_X_pow, red_pow_mulVec, anchor_apply]
    _ = 0 := by
        rw [Finset.sum_sub_distrib, sum_range_pow_mul hord, sum_range_pow_mul hord, sub_self]

private theorem aeval_sub_mulVec {g0 : G} (hord : orderOf g0 = Fintype.card G) (v : G → ℚ) :
    aeval (red (g0 * ·)) ((red (g0 * ·)).charpoly -
      ∑ i ∈ Finset.range (Fintype.card G), (X : ℚ[X]) ^ i) *ᵥ anchor v = 0 := by
  rw [map_sub, Matrix.aeval_self_charpoly, zero_sub, Matrix.neg_mulVec, aeval_geom_mulVec hord,
    neg_zero]

private theorem coeff_sub_geom (g0 : G) (j : ℕ) (hj : Fintype.card {x : G // x ≠ 1} ≤ j) :
    ((red (g0 * ·)).charpoly - ∑ i ∈ Finset.range (Fintype.card G), (X : ℚ[X]) ^ i).coeff j
      = 0 := by
  have hd := card_pt (G := G)
  have hmon := Matrix.charpoly_monic (red (fun x : G => g0 * x))
  have hdeg := Matrix.charpoly_natDegree_eq_dim (red (fun x : G => g0 * x))
  rw [coeff_sub, coeff_geom]
  rcases hj.eq_or_lt with h | h
  · have hlt : (red (fun x : G => g0 * x)).charpoly.natDegree < Fintype.card G := by omega
    rw [← h, ← hdeg, hmon.coeff_natDegree, ite_eq_left hlt, sub_self]
  · have hlt : (red (fun x : G => g0 * x)).charpoly.natDegree < j := by omega
    have hge : ¬ j < Fintype.card G := by omega
    rw [coeff_eq_zero_of_natDegree_lt hlt, ite_eq_right hge, sub_self]

omit [DecidableEq G] in
private theorem pt_ne_one {g0 : G} (hord : orderOf g0 = Fintype.card G) {k : ℕ}
    (hk : k + 1 < Fintype.card G) : g0 ^ (Fintype.card G - 1 - k) ≠ 1 := fun h => by
  have h0 := (pow_eq_pow_iff hord (i := Fintype.card G - 1 - k) (j := 0) (by omega)
    (by omega)).mp (h.trans (pow_zero g0).symm)
  omega

private theorem red_pow_cyclic {g0 : G} (hord : orderOf g0 = Fintype.card G) {m k : ℕ}
    (hmk : m ≤ k) (hk : k + 1 < Fintype.card G) :
    (red (g0 * ·) ^ m *ᵥ anchor (indS {g0 ^ (Fintype.card G - 1)}))
      ⟨g0 ^ (Fintype.card G - 1 - k), pt_ne_one hord hk⟩ = if m = k then 1 else 0 := by
  have h1 : g0 ^ m * g0 ^ (Fintype.card G - 1 - k) = g0 ^ (Fintype.card G - 1) ↔ m = k := by
    rw [← pow_add, pow_eq_pow_iff hord (by omega) (by omega)]
    omega
  have h2 : ¬ g0 ^ m * 1 = g0 ^ (Fintype.card G - 1) := by
    rw [mul_one, pow_eq_pow_iff hord (by omega) (by omega)]
    omega
  rw [red_pow_mulVec, anchor_apply, indS_singleton, indS_singleton, ite_eq_right h2, sub_zero]
  exact if_congr h1 rfl rfl

private theorem coord_aeval {g0 : G} (hord : orderOf g0 = Fintype.card G) (r : ℚ[X])
    (hk : r.natDegree + 1 < Fintype.card G) :
    (aeval (red (g0 * ·)) r *ᵥ anchor (indS {g0 ^ (Fintype.card G - 1)}))
      ⟨g0 ^ (Fintype.card G - 1 - r.natDegree), pt_ne_one hord hk⟩ = r.leadingCoeff := by
  rw [aeval_eq_sum_range, Matrix.sum_mulVec, Finset.sum_apply]
  calc ∑ m ∈ Finset.range (r.natDegree + 1), ((r.coeff m • red (g0 * ·) ^ m) *ᵥ
        anchor (indS {g0 ^ (Fintype.card G - 1)}))
        ⟨g0 ^ (Fintype.card G - 1 - r.natDegree), pt_ne_one hord hk⟩
      = ∑ m ∈ Finset.range (r.natDegree + 1), if m = r.natDegree then r.coeff m else 0 :=
        Finset.sum_congr rfl fun m hm => by
          rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
            red_pow_cyclic hord (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hk, mul_ite,
            mul_one, mul_zero]
    _ = r.leadingCoeff := by
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.self_mem_range_succ _), leadingCoeff]

/-- The letter of an element of order `n = |G|` has characteristic polynomial
`1 + X + ⋯ + X^{n-1}` in the reduced coordinates. -/
private theorem charpoly_red {g0 : G} (hord : orderOf g0 = Fintype.card G) :
    (red (g0 * ·)).charpoly = ∑ i ∈ Finset.range (Fintype.card G), (X : ℚ[X]) ^ i := by
  by_contra hne
  have hr0 := sub_ne_zero.mpr hne
  have hd := card_pt (G := G)
  have hk : ((red (g0 * ·)).charpoly -
      ∑ i ∈ Finset.range (Fintype.card G), (X : ℚ[X]) ^ i).natDegree + 1 < Fintype.card G := by
    by_contra hge
    exact hr0 (leadingCoeff_eq_zero.mp (coeff_sub_geom g0 _ (by omega)))
  have hcoord := congrFun (aeval_sub_mulVec hord (indS {g0 ^ (Fintype.card G - 1)}))
    ⟨_, pt_ne_one hord hk⟩
  rw [coord_aeval hord _ hk, Pi.zero_apply] at hcoord
  exact hr0 (leadingCoeff_eq_zero.mp hcoord)

private theorem charpoly_red_coeff {K : Type*} {δ : K → G → G} {a : K} {g0 : G}
    (ha : ∀ x, δ a x = g0 * x) (hord : orderOf g0 = Fintype.card G) :
    ∀ j ≤ Fintype.card {x : G // x ≠ 1}, (red (δ a)).charpoly.coeff j = 1 := by
  intro j hj
  have hδ : δ a = fun x => g0 * x := funext ha
  have hlt : j < Fintype.card G := by
    have hd := card_pt (G := G)
    omega
  rw [hδ, charpoly_red hord, coeff_geom, ite_eq_left hlt]

/-! ### The counting function -/

section Count

variable {K : Type*} (δ : K → G → G) (S : Finset G)

/-- The counting function `u ↦ |u⁻¹(S)|`. -/
private def cnt (u : List K) : ℚ := ((pre δ u S).card : ℚ)

omit [Group G] in
private theorem cnt_eq_sum (u : List K) : cnt δ S u = ∑ x, indS S (run δ u x) := by
  rw [cnt, pre, Finset.natCast_card_filter]
  rfl

private theorem prod_mulVec_anchor (u : List K) :
    (u.map fun c => red (δ c)).prod *ᵥ anchor (indS S) =
      anchor fun z => indS S (run δ u z) := by
  induction u with
  | nil =>
    rw [List.map_nil, List.prod_nil, Matrix.one_mulVec]
    rfl
  | cons c u ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih, red_mulVec]
    rfl

private theorem realize_red (b : K) (u : List K) :
    xv (δ b) ⬝ᵥ ((u.map fun c => red (δ c)).prod *ᵥ anchor (indS S)) =
      cnt δ S (b :: u) - cnt δ S u := by
  rw [prod_mulVec_anchor, dot_anchor, cnt_eq_sum, cnt_eq_sum]
  rfl

private theorem cnt_cons_of_mul {a : K} {g0 : G} (ha : ∀ x, δ a x = g0 * x) (u : List K) :
    cnt δ S (a :: u) = cnt δ S u := by
  rw [cnt_eq_sum, cnt_eq_sum]
  calc ∑ x, indS S (run δ (a :: u) x) = ∑ x, indS S (run δ u (g0 * x)) :=
        Finset.sum_congr rfl fun x _ => by rw [run_cons, ha]
    _ = ∑ x, indS S (run δ u x) :=
        Fintype.sum_bijective _ (Equiv.mulLeft g0).bijective _ _ fun _ => rfl

omit [Group G] in
private theorem exists_cnt_ne {δ : K → G → G} (hsync : IsSynchronizing δ) {S : Finset G}
    (hS0 : S.Nonempty) (hS1 : S.card < Fintype.card G) : ∃ w, cnt δ S w ≠ cnt δ S [] := by
  obtain ⟨w, y, hy⟩ := hsync
  refine ⟨w, fun h => ?_⟩
  rw [cnt, cnt, pre_nil, Nat.cast_inj] at h
  by_cases hyS : y ∈ S
  · have hall : pre δ w S = Finset.univ := Finset.eq_univ_of_forall fun x =>
      (mem_pre δ w S x).mpr (by rw [hy]; exact hyS)
    rw [hall, Finset.card_univ] at h
    omega
  · have hnone : pre δ w S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
      hyS (hy x ▸ (mem_pre δ w S x).mp hx)
    rw [hnone, Finset.card_empty] at h
    exact (Finset.card_pos.mpr hS0).ne h

end Count

/-- **Full-cycle extension.** If the alphabet is finite, the automaton is synchronizing and
some letter acts as left multiplication by an element `g₀` of order `n = |G|`, then every
nonempty proper `S ⊆ G` has a word `w` of length at most `n` with `|w⁻¹(S)| > |S|`. This is
the estimate behind the paper's appeal to Dubuc's theorem in the proof of Theorem 1. -/
theorem exists_circular_extension {K : Type*} [Finite K] {δ : K → G → G}
    (hsync : IsSynchronizing δ) {a : K} {g0 : G} (ha : ∀ x, δ a x = g0 * x)
    (hord : orderOf g0 = Fintype.card G) (S : Finset G) (hS0 : S.Nonempty)
    (hS1 : S.card < Fintype.card G) :
    ∃ w : List K, w.length ≤ Fintype.card G ∧ S.card < (pre δ w S).card := by
  obtain ⟨w, hw, hlt⟩ := exists_escape (fun c => red (δ c)) a (fun c => xv (δ c))
    (anchor (indS S)) (cnt δ S) (realize_red δ S) (cnt_cons_of_mul δ S ha)
    (charpoly_red_coeff ha hord) (exists_cnt_ne hsync hS0 hS1)
  have hd := card_pt (G := G)
  refine ⟨w, by omega, ?_⟩
  rwa [cnt, cnt, pre_nil, Nat.cast_lt] at hlt

end Papers.arxiv_2612_02492
