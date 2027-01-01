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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Induced sparsity and vertex links

Saturation of the projection estimate implies the Maxwell upper bound on
each sufficiently large set of directions. In a simplicial polytope, the
lower bound on the next vertex figure then forces *all* edges between
neighbours to be link edges. Repetition gives the low-dimensional faces
needed for cubical completion.
-/

open Finset
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical.Sparsity

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

/-- Indicator of an ordered edge. -/
def arc (x y : V) : ℕ := if G.Adj x y then 1 else 0

/-- Twice the number of induced edges. -/
def directed (s : Finset V) : ℕ := ∑ x ∈ s, ∑ y ∈ s, arc G x y

/-- Maxwell sparsity, in doubled form to avoid division. -/
def Sparse (d : ℕ) : Prop :=
  ∀ s : Finset V, d ≤ s.card → directed G s + (d + 1) * d ≤ 2 * d * s.card

theorem directed_univ [Fintype V] [DecidableRel G.Adj] :
    directed G univ = ∑ x, G.degree x := by
  apply sum_congr rfl
  intro x _
  have hs : G.neighborFinset x = univ.filter (G.Adj x) := by
    ext y
    simp
  rw [← G.card_neighborFinset_eq_degree, hs]
  rw [card_filter]
  apply sum_congr rfl
  intro y _
  by_cases h : G.Adj x y <;> simp [arc, h]

variable {G H} {f : W ↪ V} {v : V}

/-- The induced graph on the cone over a subset of a vertex link also
sees possible extra edges between neighbours. -/
theorem directed_cone (hv : ∀ x, G.Adj v (f x)) (s : Finset W) :
    directed G (insert v (s.map f)) =
      2 * s.card + ∑ x ∈ s, ∑ y ∈ s, arc G (f x) (f y) := by
  have hn : v ∉ s.map f := by
    intro h
    obtain ⟨x, _, he⟩ := mem_map.mp h
    exact (hv x).ne he.symm
  have ha (x : W) : arc G v (f x) = 1 := by simp [arc, hv x]
  have hb (x : W) : arc G (f x) v = 1 := by simp [arc, (hv x).symm]
  have hc : arc G v v = 0 := by simp [arc]
  simp only [directed, sum_insert hn, sum_map, ha, hb, hc, sum_add_distrib, sum_const,
    smul_eq_mul, Nat.mul_one]
  omega

theorem arc_le (he : ∀ x y, H.Adj x y → G.Adj (f x) (f y)) (x y : W) :
    arc H x y ≤ arc G (f x) (f y) := by
  by_cases h : H.Adj x y
  · simp [arc, h, he x y h]
  · simp [arc, h]

theorem cone_bound {d : ℕ} (hs : Sparse G (d + 1)) (hv : ∀ x, G.Adj v (f x))
    (s : Finset W) (hcard : d ≤ s.card) :
    (∑ x ∈ s, ∑ y ∈ s, arc G (f x) (f y)) + (d + 1) * d ≤ 2 * d * s.card := by
  have hn : v ∉ s.map f := by
    intro h
    obtain ⟨x, _, he⟩ := mem_map.mp h
    exact (hv x).ne he.symm
  have h := hs (insert v (s.map f)) (by rw [card_insert_of_notMem hn, card_map]; omega)
  rw [directed_cone hv, card_insert_of_notMem hn, card_map] at h
  nlinarith

/-- Sparsity descends to any subgraph of a neighbour graph. -/
theorem Sparse.link {d : ℕ} (hs : Sparse G (d + 1)) (hv : ∀ x, G.Adj v (f x))
    (he : ∀ x y, H.Adj x y → G.Adj (f x) (f y)) : Sparse H d := by
  intro s hcard
  apply le_trans _ (cone_bound hs hv s hcard)
  exact Nat.add_le_add_right (sum_le_sum fun x _ => sum_le_sum fun y _ => arc_le he x y) _

/-- Saturation on a link rules out every extra edge. -/
theorem Sparse.reflects [Fintype W] {d : ℕ} (hs : Sparse G (d + 1))
    (hv : ∀ x, G.Adj v (f x)) (he : ∀ x y, H.Adj x y → G.Adj (f x) (f y))
    (hcard : d ≤ Fintype.card W)
    (hlower : 2 * d * Fintype.card W ≤ directed H univ + (d + 1) * d)
    (x y : W) (h : G.Adj (f x) (f y)) : H.Adj x y := by
  have hbound := cone_bound hs hv univ (by simpa using hcard)
  rw [card_univ] at hbound
  have hmono (a : W) (_ : a ∈ univ) :
      ∑ b, arc H a b ≤ ∑ b, arc G (f a) (f b) :=
    sum_le_sum fun b _ => arc_le he a b
  have hl := sum_le_sum hmono
  unfold directed at hlower
  have hrow := (sum_eq_sum_iff_of_le hmono).mp (by omega) x (mem_univ _)
  have heq := (sum_eq_sum_iff_of_le (fun b (_ : b ∈ univ) => arc_le he x b)).mp
    hrow y (mem_univ _)
  by_contra hn
  simp [arc, h, hn] at heq

end Cubical.Sparsity

end
end Papers.arxiv_2612_40165
