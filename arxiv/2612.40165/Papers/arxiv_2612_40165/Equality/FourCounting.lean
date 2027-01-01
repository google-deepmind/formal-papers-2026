/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.Equality.GraphProjection
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The dimension-four count in the second neighbourhood

The weights in the double counting argument are numbers of common
neighbours. For two distinct vertices these are at most two, and a
weight of two records a unique square. We sum over the complement of
the first neighbourhood, allowing vertices farther than distance three
to contribute zero. This removes any connectivity assumption from the
counting argument.
-/

open Finset Cubical.Bipartite
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical.Four

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of common neighbours. -/
def common (x y : V) : ℕ := incidences G (G.neighborFinset x) y

/-- All vertices reached by two edges from the centre, including the
centre itself when it has positive degree. -/
def second (w : V) : Finset V := univ.filter fun x => 0 < common G w x

@[simp] theorem mem_second (w x : V) : x ∈ second G w ↔ 0 < common G w x := by
  simp [second]

theorem common_symm (x y : V) : common G x y = common G y x := by
  unfold common incidences
  congr 1
  ext a
  simp only [mem_filter, SimpleGraph.mem_neighborFinset, and_comm]

@[simp] theorem common_self (w : V) : common G w w = G.degree w := by
  unfold common incidences
  exact card_filter_eq_iff.mpr (fun x hx => (G.mem_neighborFinset w x).mp hx)

theorem common_pos {x y a : V} (hx : G.Adj x a) (hy : G.Adj y a) :
    0 < common G x y :=
  card_pos.mpr ⟨a, mem_filter.mpr ⟨(G.mem_neighborFinset x a).mpr hx, hy⟩⟩

theorem neighbor_subset_second {w a : V} (ha : a ∈ G.neighborFinset w) :
    G.neighborFinset a ⊆ second G w := by
  intro x hx
  rw [mem_second]
  exact common_pos G ((G.mem_neighborFinset w a).mp ha)
    ((G.mem_neighborFinset a x).mp hx).symm

theorem second_filter {w a : V} (ha : a ∈ G.neighborFinset w) :
    (second G w).filter (G.Adj a) = G.neighborFinset a := by
  ext x
  rw [mem_filter, ← G.mem_neighborFinset]
  exact ⟨And.right, fun hx => ⟨neighbor_subset_second G ha hx, hx⟩⟩

omit [Fintype V] in
/-- The weighted incidence identity. -/
theorem sum_incidences (s t : Finset V) (f : V → ℕ) :
    ∑ a ∈ s, ∑ x ∈ t with G.Adj a x, f x = ∑ x ∈ t, incidences G s x * f x := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  calc
    _ = ∑ a ∈ s with G.Adj x a, f x := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      simp [SimpleGraph.adj_comm (G := G) a x]
    _ = incidences G s x * f x := by rw [sum_const, smul_eq_mul]; rfl

/-- Number of edges from the first into the second neighbourhood. -/
theorem sum_degrees (w : V) :
    ∑ a ∈ G.neighborFinset w, G.degree a = ∑ x ∈ second G w, common G w x := by
  have h := sum_incidences G (G.neighborFinset w) (second G w) (fun _ => 1)
  simp only [sum_const, smul_eq_mul, Nat.mul_one] at h
  rw [← show ∑ x ∈ second G w, incidences G (G.neighborFinset w) x =
      ∑ x ∈ second G w, common G w x from rfl, ← h]
  apply sum_congr rfl
  intro a ha
  rw [second_filter G ha, G.card_neighborFinset_eq_degree]

/-- Summing common-neighbour counts in one order or the other. -/
theorem sum_common (w q : V) :
    ∑ a ∈ G.neighborFinset w, common G q a =
      ∑ x ∈ (second G w).filter (G.Adj q), common G w x := by
  have h := sum_incidences G (G.neighborFinset w)
    ((second G w).filter (G.Adj q)) (fun _ => 1)
  simp only [sum_const, smul_eq_mul, Nat.mul_one] at h
  change _ = ∑ x ∈ (second G w).filter (G.Adj q), incidences G (G.neighborFinset w) x
  rw [← h]
  apply sum_congr rfl
  intro a ha
  unfold common incidences
  congr 1
  ext x
  simp only [mem_filter, SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => ⟨⟨neighbor_subset_second G ha ((G.mem_neighborFinset a x).mpr h.2),
    h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

/-- For `q` outside the first neighbourhood this counts squares opposite
a neighbour of the centre. -/
def squares (w q : V) : ℕ :=
  ∑ a ∈ G.neighborFinset w, (common G q a - 1)

/-- The number of edges from `q` into the second neighbourhood. -/
def inward (w q : V) : ℕ := incidences G (second G w) q

/-- Vertices of distance three saturating the local square bound. -/
def good (w : V) : Finset V :=
  (univ \ G.neighborFinset w).filter fun q => 0 < inward G w q ∧ squares G w q = inward G w q

@[simp] theorem mem_good (w q : V) :
    q ∈ good G w ↔ ¬G.Adj w q ∧ 0 < inward G w q ∧ squares G w q = inward G w q := by
  simp [good]

/-- In dimension four vanishing local excess gives this sum at every
vertex by the first-neighbourhood argument. -/
def Sharp : Prop := ∀ w, (∑ z, (common G w z - 1)) + 7 = 4 * G.degree w

/-- Distinct vertices have at most two common neighbours. -/
def PairBound : Prop := ∀ x y, x ≠ y → common G x y ≤ 2

theorem degree_sum_exact (h : Sharp G) (w : V) :
    (∑ a ∈ G.neighborFinset w, G.degree a) + 7 =
      (second G w).card + 4 * G.degree w := by
  rw [sum_degrees]
  have he : ∑ x ∈ second G w, (common G w x - 1) = ∑ x, (common G w x - 1) := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    rw [mem_second] at hx
    omega
  have hs : ∑ x ∈ second G w, common G w x = (second G w).card +
      ∑ x ∈ second G w, (common G w x - 1) := by
    calc
      _ = ∑ x ∈ second G w, (1 + (common G w x - 1)) := by
        apply sum_congr rfl
        intro x hx
        rw [mem_second] at hx
        omega
      _ = _ := by simp [sum_add_distrib]
  rw [hs, he]
  have := h w
  omega

theorem square_sum_exact (h : Sharp G) (w : V) :
    (∑ q, squares G w q) + 7 * G.degree w =
      4 * ∑ a ∈ G.neighborFinset w, G.degree a := by
  unfold squares
  rw [sum_comm]
  have hh := sum_congr (s₁ := G.neighborFinset w) rfl (fun a _ => h a)
  simp only [sum_add_distrib, sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree,
    ← mul_sum] at hh
  rw [Nat.mul_comm 7, ← hh]
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro q _
  rw [common_symm G q a]

/-- The contribution at the first neighbours themselves. -/
theorem internal_square_sum (w : V) :
    (∑ q ∈ G.neighborFinset w, squares G w q) + G.degree w * G.degree w =
      ∑ x ∈ second G w, common G w x * common G w x := by
  have hs := sum_incidences G (G.neighborFinset w) (second G w) (common G w)
  change _ = ∑ x ∈ second G w, incidences G (G.neighborFinset w) x * common G w x
  rw [← hs]
  have hd : G.degree w * G.degree w = ∑ _ ∈ G.neighborFinset w, G.degree w := by simp
  rw [hd, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  rw [second_filter G hq]
  have hsum : ∑ x ∈ G.neighborFinset q, common G w x =
      ∑ a ∈ G.neighborFinset w, common G q a := by
    rw [sum_common G w q, second_filter G hq]
  rw [hsum, show G.degree w = ∑ _ ∈ G.neighborFinset w, 1 by simp, squares,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  exact Nat.sub_add_cancel (common_pos G ((G.mem_neighborFinset w q).mp hq).symm
    ((G.mem_neighborFinset w a).mp ha).symm)

/-- Only the centre can have a weight outside `{1,2}` in this sum.
For either allowed weight, its square equals three times it minus two. -/
theorem sum_squared_weights (hb : PairBound G) (w : V) (hw : 0 < G.degree w) :
    (∑ x ∈ second G w, common G w x * common G w x) +
        2 * (second G w).card + 3 * G.degree w =
      3 * (∑ x ∈ second G w, common G w x) + (G.degree w * G.degree w + 2) := by
  have hw' : w ∈ second G w := by simpa using hw
  have h (x : V) (hx : x ∈ second G w) :
      common G w x * common G w x + 2 + (if x = w then 3 * G.degree w else 0) =
        3 * common G w x + (if x = w then G.degree w * G.degree w + 2 else 0) := by
    by_cases h : x = w
    · subst x
      simp only [common_self, ↓reduceIte]
      omega
    · have hpos := (mem_second G w x).mp hx
      have hle := hb w x (Ne.symm h)
      have hcases : common G w x = 1 ∨ common G w x = 2 := by omega
      rcases hcases with h₁ | h₂
      · simp [h, h₁]
      · simp [h, h₂]
  have hs := sum_congr rfl h
  simp only [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq', hw', ↓reduceIte,
    ← mul_sum] at hs
  rw [Nat.mul_comm 2]
  exact hs

/-- The first of the two totals used in the dimension-four argument.
We avoid subtraction in the conclusion. -/
theorem outer_square_sum (h : Sharp G) (hb : PairBound G) (w : V) (hw : 0 < G.degree w) :
    (∑ q ∈ univ \ G.neighborFinset w, squares G w q) + 9 = 3 * (second G w).card := by
  have h₀ := sum_sdiff (f := squares G w) (subset_univ (G.neighborFinset w))
  have h₁ := degree_sum_exact G h w
  have h₂ := square_sum_exact G h w
  have h₃ := internal_square_sum G w
  have h₄ := sum_squared_weights G hb w hw
  rw [← sum_degrees] at h₄
  omega

/-- Apply the projection inequality a second time, with the colours reversed.
The number eight is the dimension of all motions in the sharp case. -/
theorem outer_inward_sum (h : Sharp G) (w : V)
    (hproj : 8 + ∑ q, (inward G w q - 1) ≤ 4 * (second G w).card) :
    (∑ q ∈ univ \ G.neighborFinset w, (inward G w q - 1)) + 3 * G.degree w + 1 ≤
      3 * (second G w).card := by
  have h₀ := sum_sdiff (f := fun q => inward G w q - 1) (subset_univ (G.neighborFinset w))
  have h₁ := degree_sum_exact G h w
  have h₂ : (∑ q ∈ G.neighborFinset w, (inward G w q - 1)) + G.degree w =
      ∑ a ∈ G.neighborFinset w, G.degree a := by
    rw [show G.degree w = ∑ _ ∈ G.neighborFinset w, 1 by simp, ← sum_add_distrib]
    apply sum_congr rfl
    intro q hq
    unfold inward incidences
    rw [second_filter G hq, G.card_neighborFinset_eq_degree]
    have hpos : 0 < (G.neighborFinset q).card :=
      card_pos.mpr ⟨w, (G.mem_neighborFinset q w).mpr ((G.mem_neighborFinset w q).mp hq).symm⟩
    exact Nat.sub_add_cancel hpos
  omega

theorem square_bound (hb : PairBound G) (w q : V) (hq : q ∉ G.neighborFinset w) :
    squares G w q ≤ inward G w q ∧
      (squares G w q = inward G w q →
        (∀ x ∈ (second G w).filter (G.Adj q), common G w x = 2) ∧
        ∀ a ∈ G.neighborFinset w, common G q a = 0 ∨ common G q a = 2) := by
  have hleft (a : V) (ha : a ∈ G.neighborFinset w) :
      2 * (common G q a - 1) ≤ common G q a := by
    have := hb q a (fun h => hq (h.symm ▸ ha))
    omega
  have hright (x : V) (hx : x ∈ (second G w).filter (G.Adj q)) :
      common G w x ≤ 2 := by
    apply hb
    intro h
    have hqx := (mem_filter.mp hx).2
    rw [← h] at hqx
    exact hq ((G.mem_neighborFinset w q).mpr hqx.symm)
  have hl := sum_le_sum hleft
  have hr := sum_le_sum hright
  have hm := sum_common G w q
  have hs : ∑ a ∈ G.neighborFinset w, 2 * (common G q a - 1) = 2 * squares G w q :=
    (mul_sum _ _ _).symm
  have hi : ∑ _ ∈ (second G w).filter (G.Adj q), 2 = 2 * inward G w q := by
    rw [sum_const, smul_eq_mul, Nat.mul_comm]
    rfl
  refine ⟨by omega, ?_⟩
  intro heq
  have hleq := (sum_eq_sum_iff_of_le hleft).mp (by omega)
  have hreq := (sum_eq_sum_iff_of_le hright).mp (by omega)
  refine ⟨hreq, ?_⟩
  intro a ha
  have := hleq a ha
  omega

/-- At least `3m - 8` different opposite vertices yield cube boundaries.
The subsequent geometric argument identifies these boundaries and removes
the `2m - 4` actual facets. -/
theorem good_count (h : Sharp G) (hb : PairBound G) (w : V) (hw : 0 < G.degree w)
    (hproj : 8 + ∑ q, (inward G w q - 1) ≤ 4 * (second G w).card) :
    3 * G.degree w ≤ (good G w).card + 8 := by
  have hs := outer_square_sum G h hb w hw
  have hi := outer_inward_sum G h w hproj
  have hle (q : V) (hq : q ∈ univ \ G.neighborFinset w) :
      squares G w q ≤ inward G w q - 1 +
        (if 0 < inward G w q ∧ squares G w q = inward G w q then 1 else 0) := by
    have := (square_bound G hb w q (mem_sdiff.mp hq).2).1
    split <;> omega
  have hsum := sum_le_sum hle
  rw [sum_add_distrib, sum_boole, Nat.cast_id] at hsum
  unfold good
  omega

end Cubical.Four

end
end Papers.arxiv_2612_40165
