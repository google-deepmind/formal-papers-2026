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

public import Papers.arxiv_2612_40165.Equality.Sparse
public import Papers.arxiv_2612_40165.Equality.FourMotion

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Sparsity in the first neighbourhood

An ordered edge of a vertex figure has an opposite corner. No such
corner sees more than two of the selected directions. Thus the
projection inequality controls every induced subgraph, even when the
selected directions do not themselves form a face.
-/

open Finset
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical.Sparsity

open Bipartite

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {H : SimpleGraph W} {w : V} {f : W ↪ V}

private def pair (G : SimpleGraph V) [DecidableRel G.Adj] (f : W ↪ V) (x y : W) (z : V) : ℕ :=
  if G.Adj z (f x) ∧ G.Adj z (f y) ∧ x ≠ y then 1 else 0

omit [Fintype V] in
private theorem pair_sum (s : Finset W) (z : V) :
    ∑ x ∈ s, ∑ y ∈ s, pair G f x y z =
      incidences G (s.map f) z * (incidences G (s.map f) z - 1) := by
  let t := s.filter (fun x => G.Adj z (f x))
  have hc : incidences G (s.map f) z = t.card := by
    unfold incidences
    rw [filter_map, card_map]
    rfl
  rw [hc, ← sum_const_nat (s := t) (f := fun _ => t.card - 1) (fun _ _ => rfl)]
  unfold t
  rw [sum_filter]
  apply sum_congr rfl
  intro x hx
  by_cases h : G.Adj z (f x)
  · have hxt : x ∈ t := mem_filter.mpr ⟨hx, h⟩
    rw [ite_eq_left h]
    change _ = t.card - 1
    rw [← card_erase_of_mem hxt]
    have he : t.erase x = s.filter (fun y => G.Adj z (f y) ∧ x ≠ y) := by
      ext y
      simp only [t, mem_erase, mem_filter]
      tauto
    rw [he, card_filter]
    apply sum_congr rfl
    intro y _
    simp [pair, h]
  · simp [pair, h]

theorem link_edges_le (hv : ∀ x, G.Adj w (f x))
    (hop : ∀ x y, H.Adj x y → ∃ z ≠ w, G.Adj z (f x) ∧ G.Adj z (f y))
    (hpair : ∀ z ≠ w, Four.common G w z ≤ 2) (s : Finset W) :
    directed H s + 2 * (s.card - 1) ≤ 2 * ∑ z, (incidences G (s.map f) z - 1) := by
  have hp (x y : W) : arc H x y ≤ ∑ z ∈ univ.erase w, pair G f x y z := by
    by_cases h : H.Adj x y
    · obtain ⟨z, hne, h₁, h₂⟩ := hop x y h
      have hz : z ∈ univ.erase w := mem_erase.mpr ⟨hne, mem_univ _⟩
      apply le_trans _ (single_le_sum (f := pair G f x y) (fun _ _ => Nat.zero_le _) hz)
      simp [arc, pair, h, h₁, h₂, h.ne]
    · simp [arc, h]
  have hw : incidences G (s.map f) w = s.card := by
    unfold incidences
    rw [card_filter_eq_iff.mpr, card_map]
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    exact hv a
  have hs : s.map f ⊆ G.neighborFinset w := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    exact (G.mem_neighborFinset w _).mpr (hv a)
  have he (z : V) (hz : z ∈ univ.erase w) :
      ∑ x ∈ s, ∑ y ∈ s, pair G f x y z ≤ 2 * (incidences G (s.map f) z - 1) := by
    rw [pair_sum]
    exact Nat.mul_le_mul_right _ (le_trans (card_le_card (filter_subset_filter _ hs))
      (hpair z (mem_erase.mp hz).1))
  rw [← sum_erase_add _ _ (mem_univ w), hw, Nat.mul_add]
  apply Nat.add_le_add_right
  unfold directed
  apply le_trans (sum_le_sum (fun x _ => sum_le_sum (fun y _ => hp x y)))
  simp_rw [sum_comm (s := s) (t := univ.erase w)]
  rw [Finset.mul_sum]
  exact sum_le_sum he

variable {c : G.Coloring Bool} {d : ℕ} {p : White c → Fin d → ℝ}

omit [DecidableRel G.Adj] in
theorem dimOn_le_of_zero (s t : Finset V)
    (h : ∀ m : Solutions c p, ZeroOn c p m t → ZeroOn c p m s) :
    dimOn c p s ≤ dimOn c p t := by
  let L := fun T => Projection.black (black c) (white c) p (vectorSet c T)
  have hk : LinearMap.ker (L t) ≤ LinearMap.ker (L s) := by
    intro m hm
    have hz : ZeroOn c p m t := fun a ha =>
      congrFun (LinearMap.mem_ker.mp hm) ⟨a, (mem_vectorSet c t a).mpr ha⟩
    apply LinearMap.mem_ker.mpr
    funext a
    exact h m hz a.val ((mem_vectorSet c s a.val).mp a.property)
  change Module.finrank ℝ (LinearMap.range (L s)) ≤ Module.finrank ℝ (LinearMap.range (L t))
  have hs := (L s).finrank_range_add_finrank_ker
  have ht := (L t).finrank_range_add_finrank_ker
  have hle := Submodule.finrank_mono hk
  omega

theorem sparse_of_projection (hd : 2 ≤ d) (w : White c)
    (hv : ∀ x, G.Adj w.val (f x))
    (hop : ∀ x y, H.Adj x y → ∃ z ≠ w.val, G.Adj z (f x) ∧ G.Adj z (f y))
    (hpair : ∀ z ≠ w.val, Four.common G w.val z ≤ 2)
    (hsurj : Function.Surjective (bipartiteSystem d (black c) (white c) p))
    (hpins : AnyPins c p)
    (hdim : 1 + d.choose 2 ≤ dimOn c p (G.neighborFinset w.val)) :
    Sparse H (d - 1) := by
  intro s hcard
  have hs : s.map f ⊆ G.neighborFinset w.val := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    exact (G.mem_neighborFinset w.val _).mpr (hv a)
  have hb (a : V) (ha : a ∈ s.map f) : c a = false :=
    color_black_of_adj_white c w ((G.mem_neighborFinset w.val _).mp (hs ha))
  have hproj := projection_inequality c p hsurj (s.map f) hb
  rw [card_map] at hproj
  have hlow : dimOn c p (G.neighborFinset w.val) ≤ dimOn c p (s.map f) := by
    obtain ⟨t, ht, htc⟩ := exists_subset_card_eq (show d - 1 ≤ (s.map f).card by
      rwa [card_map])
    apply dimOn_le_of_zero
    intro m hm
    exact hpins w t htc (Subset.trans ht hs) m (fun a ha => hm a (ht ha))
  have hlink := link_edges_le hv hop hpair s
  have hc := Nat.add_one_mul_choose_eq (d - 1) 1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d), Nat.choose_one_right] at hc
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d), hc]
  have hi : d * s.card = (d - 1) * s.card + s.card := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  rw [Nat.mul_assoc]
  change directed H s + d.choose 2 * 2 ≤ 2 * ((d - 1) * s.card)
  omega

end Cubical.Sparsity

end
end Papers.arxiv_2612_40165
