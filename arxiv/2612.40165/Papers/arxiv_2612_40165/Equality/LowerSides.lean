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

public import Papers.arxiv_2612_40165.Equality.GeometricTile

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Translating a clique to a neighbouring vertex

The two directions `i,j` determine their common square using any
lower tile outside them. Three directions fit inside one lower tile
because `k ≥ 4`. Its square at the end of the `i`-edge proves that
the translated directions again form a clique.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope Cubical

variable {n k : ℕ} {P : ConvexPolytope n} {v : VertexType P}

/-- The sides containing the base vertex. -/
structure LowerSides (v : VertexType P) (a : Fin k → VertexType P) where
  /-- The lower tile in each coordinate direction. -/
  tile : (i : Fin k) → Tile (polytopeGraph P) i
  /-- All lower tiles start at the specified vertex. -/
  base : ∀ i, (tile i).map ∅ = v
  /-- Their coordinate edges are the prescribed edges. -/
  axes : ∀ i j, j ≠ i → (tile i).map {j} = a j
  /-- Each tile is realized by a face. -/
  geometric : ∀ i, GeometricTile P (tile i)

theorem AllCorners.lower_sides (h : AllCorners P k) (hc : IsCubical P)
    (hk : 3 ≤ k) (hkd : k ≤ P.dim) (a : Fin k → VertexType P)
    (ha : Function.Injective a) (hcl : CornerClique v (Finset.univ.image a)) :
    Nonempty (LowerSides v a) := by
  have hex (i : Fin k) := h.tile hc hk hkd (fun j : Free i => a j.val)
    (ha.comp Subtype.val_injective) (hcl.mono (by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨j.val, Finset.mem_univ _, rfl⟩))
  choose T hT haxes hgeo using hex
  exact ⟨⟨T, hT, fun i j he => haxes i ⟨j, he⟩, hgeo⟩⟩

namespace LowerSides

variable {a : Fin k → VertexType P} (L : LowerSides v a)
    (h : SharpEdge P) (hc : IsCubical P) (hd : 4 ≤ P.dim)

theorem agree (s : Finset (Fin k)) {i j : Fin k} (hi : i ∉ s) (hj : j ∉ s)
    (hb : Four.PairBound (polytopeGraph P)) :
    (L.tile i).map s = (L.tile j).map s := by
  have hs (l : Fin k) (hl : l ∈ s) : l ≠ i ∧ l ≠ j ∧ l ∉ (∅ : Finset (Fin k)) :=
    ⟨fun e => hi (e ▸ hl), fun e => hj (e ▸ hl), Finset.notMem_empty _⟩
  simpa using Tile.agree hb (L.tile i) (L.tile j) ∅ ((L.base i).trans (L.base j).symm)
    s hs (fun l hl => (L.axes i l (hs l hl).1).trans (L.axes j l (hs l hl).2.1).symm)

theorem pair_exists (hb : Four.PairBound (polytopeGraph P)) (hk : 3 ≤ k)
    (i j : Fin k) :
    ∃ x, ∀ l, l ≠ i → l ≠ j → (L.tile l).map {i, j} = x := by
  obtain ⟨m, hmi, hmj⟩ := third (by simpa using hk : 3 ≤ Fintype.card (Fin k)) i j
  refine ⟨(L.tile m).map {i,j}, ?_⟩
  intro l hli hlj
  exact L.agree _ (by simp [hli, hlj]) (by simp [hmi, hmj]) hb

theorem translated_injective (hk : 4 ≤ k) (i : Fin k)
    (x : Free i → VertexType P)
    (hx : ∀ j : Free i, ∀ l, l ≠ i → l ≠ j.val → (L.tile l).map {i,j.val} = x j) :
    Function.Injective x := by
  intro j r he
  by_contra hn
  have hjr : j.val ≠ r.val := fun h => hn (Subtype.ext h)
  obtain ⟨l, hli, hlj, hlr⟩ := fourth (by simpa using hk : 4 ≤ Fintype.card (Fin k))
    i j.val r.val
  rw [← hx j l hli hlj, ← hx r l hli hlr] at he
  exact (L.tile l).separate _ _ j.val hlj.symm (by simp)
    (by simp [j.property, hjr]) he

include h hc hd

theorem translated_clique (hk : 4 ≤ k) (i : Fin k)
    (x : Free i → VertexType P)
    (hx : ∀ j : Free i, ∀ l, l ≠ i → l ≠ j.val → (L.tile l).map {i,j.val} = x j) :
    CornerClique (a i) (Finset.univ.image x) := by
  have he (j : Free i) : (polytopeGraph P).Adj (a i) (x j) := by
    obtain ⟨l, hli, hlj⟩ := third (by rw [Fintype.card_fin]; omega) i j.val
    rw [← L.axes l i hli.symm, ← hx j l hli hlj, Finset.pair_comm]
    exact (L.tile l).adjacent _ _ hlj.symm (by simpa using j.property)
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact he j
  intro y hy z hz hyz
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
  have hjr : j.val ≠ r.val := fun h => hyz (congrArg x (Subtype.ext h))
  obtain ⟨l, hli, hlj, hlr⟩ := fourth (by simpa using hk : 4 ≤ Fintype.card (Fin k))
    i j.val r.val
  let T := L.tile l
  let t : Finset (Fin k) := {r.val,i,j.val}
  have hn : a i ≠ T.map t := by
    rw [← L.axes l i hli.symm]
    exact (T.separate t {i} r.val hlr.symm (by simp [t]) (by simpa using r.property)).symm
  have hj : (polytopeGraph P).Adj (T.map t) (x j) := by
    rw [← hx j l hli hlj]
    exact (T.adjacent {i,j.val} r.val hlr.symm (by simp [r.property, hjr.symm])).symm
  have hr : (polytopeGraph P).Adj (T.map t) (x r) := by
    rw [← hx r l hli hlr]
    have ht : t = insert j.val {i,r.val} := by
      ext z
      simp only [t, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [ht]
    exact (T.adjacent {i,r.val} j.val hlj.symm (by simp [j.property, hjr])).symm
  obtain ⟨F, hF⟩ := h.four_cycle hc hd hn hyz (he j) hj (he r) hr
  refine ⟨F.val.val, F.val.property, F.property.1, F.property.2, ?_, ?_⟩
  · rw [← mem_faceVertices, hF]
    simp
  · rw [← mem_faceVertices, hF]
    simp

theorem upper_sides (hall : AllCorners P k) (hk : 4 ≤ k) (hkd : k ≤ P.dim) :
    ∃ U : (i : Fin k) → Tile (polytopeGraph P) i,
      Matching L.tile U ∧ ∀ i, GeometricTile P (U i) := by
  have hex (i : Fin k) :
      ∃ T : Tile (polytopeGraph P) i, T.map ∅ = a i ∧
        (∀ j : Free i, ∀ l, l ≠ i → l ≠ j.val → T.map {j.val} = (L.tile l).map {i,j.val}) ∧
        GeometricTile P T := by
    choose x hx using fun j : Free i => L.pair_exists (h.pair_bound hc hd) (by omega) i j.val
    obtain ⟨T, ht, haxis, hgeo⟩ := hall.tile hc (by omega) hkd x
      (L.translated_injective hk i x hx) (L.translated_clique h hc hd hk i x hx)
    exact ⟨T, ht, fun j l hli hlj => (haxis j).trans (hx j l hli hlj).symm, hgeo⟩
  choose U hu haxis hgeo using hex
  refine ⟨U, ?_, hgeo⟩
  exact ⟨fun i j => (L.base i).trans (L.base j).symm,
    fun i j l hli hlj => (L.axes i l hli).trans (L.axes j l hlj).symm,
    fun i j hij => (hu i).trans (L.axes j i hij).symm,
    fun i j l hij hli hlj => haxis i ⟨l, hli⟩ j hij.symm hlj.symm⟩

end LowerSides
end PolytopeGeometry

end
end Papers.arxiv_2612_40165
