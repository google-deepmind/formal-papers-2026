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

public import Papers.arxiv_2612_40165.Equality.FourCounting

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Identifying a cube from a sharp opposite vertex

For a good vertex, the two middle layers have equal size. Every vertex
in each layer is incident with exactly two in the other. When the motion
argument bounds the layer size by three, the non-edges give a matching
between two triples. This is the incidence pattern of a cube.
-/

open Finset Cubical.Bipartite
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace Cubical.Four

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The two middle layers between a centre and a good opposite vertex. -/
def upper (w q : V) : Finset V := (second G w).filter (G.Adj q)

/-- Neighbours of the base vertex that have two common neighbours with the opposite vertex. -/
def lower (w q : V) : Finset V := (G.neighborFinset w).filter fun a => common G q a = 2

@[simp] theorem mem_upper (w q x : V) :
    x ∈ upper G w q ↔ 0 < common G w x ∧ G.Adj q x := by simp [upper]

@[simp] theorem mem_lower (w q a : V) :
    a ∈ lower G w q ↔ G.Adj w a ∧ common G q a = 2 := by simp [lower]

theorem pair_unique (hb : PairBound G) {x y a b z : V}
    (hne : x ≠ y) (ha : G.Adj x a) (ha' : G.Adj y a)
    (hb₁ : G.Adj x b) (hb₂ : G.Adj y b) (hab : a ≠ b)
    (hz : G.Adj x z) (hz' : G.Adj y z) : z = a ∨ z = b := by
  by_contra! h
  have hc : 2 < common G x y := by
    refine two_lt_card.mpr ⟨z, ?_, a, ?_, b, ?_, h.1, h.2, hab⟩
    · exact mem_filter.mpr ⟨(G.mem_neighborFinset x z).mpr hz, hz'⟩
    · exact mem_filter.mpr ⟨(G.mem_neighborFinset x a).mpr ha, ha'⟩
    · exact mem_filter.mpr ⟨(G.mem_neighborFinset x b).mpr hb₁, hb₂⟩
  exact (hb x y hne).not_gt hc

theorem two_common {x y : V} (h : common G x y = 2) :
    ∃ a b, G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b ∧ a ≠ b := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < common G x y by omega)
  simp only [mem_filter, SimpleGraph.mem_neighborFinset] at ha hb
  exact ⟨a, b, ha.1, ha.2, hb.1, hb.2, hab⟩

theorem other_common {x y a : V} (h : common G x y = 2) :
    ∃ b, G.Adj x b ∧ G.Adj y b ∧ a ≠ b := by
  obtain ⟨b, c, hb, hb', hc, hc', hbc⟩ := two_common G h
  by_cases hab : a = b
  · exact ⟨c, hc, hc', hab ▸ hbc⟩
  · exact ⟨b, hb, hb', hab⟩

variable {G} {w q : V}

theorem upper_common (hb : PairBound G) (hg : q ∈ good G w)
    {x : V} (hx : x ∈ upper G w q) : common G w x = 2 := by
  obtain ⟨hq, _, heq⟩ := (mem_good G w q).mp hg
  exact ((square_bound G hb w q (by simpa using hq)).2 heq).1 x hx

theorem in_lower (hb : PairBound G) (hg : q ∈ good G w)
    {x a : V} (hx : x ∈ upper G w q) (ha : G.Adj w a) (hxa : G.Adj x a) :
    a ∈ lower G w q := by
  obtain ⟨hq, _, heq⟩ := (mem_good G w q).mp hg
  have h := ((square_bound G hb w q (by simpa using hq)).2 heq).2 a
    ((G.mem_neighborFinset w a).mpr ha)
  have hp := common_pos G ((mem_upper G w q x).mp hx).2 hxa.symm
  exact (mem_lower G w q a).mpr ⟨ha, by omega⟩

theorem lower_card (hb : PairBound G) (hg : q ∈ good G w) :
    (lower G w q).card = inward G w q := by
  obtain ⟨hq, _, heq⟩ := (mem_good G w q).mp hg
  have h (a : V) (ha : a ∈ G.neighborFinset w) :
      common G q a - 1 = if common G q a = 2 then 1 else 0 := by
    have := ((square_bound G hb w q (by simpa using hq)).2 heq).2 a ha
    split <;> omega
  have hs := sum_congr rfl h
  rw [sum_boole, Nat.cast_id] at hs
  exact hs.symm.trans heq

/-- Two distinct vertices of the upper layer cannot share two neighbours
in the lower layer: the latter would already share the centre. -/
theorem middle_unique (hb : PairBound G) (hg : q ∈ good G w)
    {x y a b : V} (hx : x ∈ upper G w q) (hy : y ∈ upper G w q) (hxy : x ≠ y)
    (ha : G.Adj w a) (ha₁ : G.Adj x a) (ha₂ : G.Adj y a)
    (hb' : G.Adj w b) (hb₁ : G.Adj x b) (hb₂ : G.Adj y b) : a = b := by
  have hq := ((mem_good G w q).mp hg).1
  have hwx : w ≠ x := fun h => hq (h.symm ▸ ((mem_upper G w q x).mp hx).2.symm)
  have hwy : w ≠ y := fun h => hq (h.symm ▸ ((mem_upper G w q y).mp hy).2.symm)
  by_contra hab
  exact (pair_unique G hb hab ha.symm hb'.symm ha₁.symm hb₁.symm hwx ha₂.symm hb₂.symm).elim
    hwy.symm hxy.symm

/-- Each upper vertex misses at least one lower vertex. The proof uses
the cap on common neighbours, so a four-cycle in the middle layers is
excluded without assuming the size of either layer. -/
theorem exists_nonedge (hb : PairBound G) (hg : q ∈ good G w)
    {x : V} (hx : x ∈ upper G w q) :
    ∃ c ∈ lower G w q, ¬ G.Adj x c := by
  obtain ⟨a, _, ha, hxa, _, _, _⟩ := two_common G (upper_common hb hg hx)
  have ha' := (mem_lower G w q a).mp (in_lower hb hg hx ha hxa)
  obtain ⟨y, hqy, hay, hxy⟩ := other_common G (a := x) ha'.2
  have hy : y ∈ upper G w q :=
    (mem_upper G w q y).mpr ⟨common_pos G ha hay.symm, hqy⟩
  obtain ⟨c, hc, hyc, hac⟩ := other_common G (a := a) (upper_common hb hg hy)
  exact ⟨c, in_lower hb hg hy hc hyc,
    fun hxc => hac (middle_unique hb hg hx hy hxy ha hxa hay.symm hc hxc hyc)⟩

theorem inward_ge_three (hb : PairBound G) (hg : q ∈ good G w) :
    3 ≤ inward G w q := by
  have hp : 0 < (upper G w q).card := ((mem_good G w q).mp hg).2.1
  obtain ⟨x, hx⟩ := card_pos.mp hp
  obtain ⟨a, b, ha, hxa, hb', hxb, hab⟩ := two_common G (upper_common hb hg hx)
  obtain ⟨c, hc, hxc⟩ := exists_nonedge hb hg hx
  have hgt : 2 < (lower G w q).card :=
    two_lt_card.mpr ⟨a, in_lower hb hg hx ha hxa, b, in_lower hb hg hx hb' hxb,
      c, hc, hab, fun h => hxc (h ▸ hxa), fun h => hxc (h ▸ hxb)⟩
  rwa [lower_card hb hg] at hgt

/-- There are three neighbours at each end. The missing adjacencies
between the triples give the matching of opposite vertices. -/
structure CubeTriple {V : Type*} (G : SimpleGraph V) (w q : V) where
  /-- The three neighbours of the base vertex. -/
  low : Fin 3 → V
  /-- The three neighbours of the opposite vertex. -/
  high : Fin 3 → V
  /-- The lower labels are distinct. -/
  low_inj : Function.Injective low
  /-- The upper labels are distinct. -/
  high_inj : Function.Injective high
  /-- Each lower vertex is adjacent to the base vertex. -/
  low_adj : ∀ i, G.Adj w (low i)
  /-- Each upper vertex is adjacent to the opposite vertex. -/
  high_adj : ∀ i, G.Adj q (high i)
  /-- An upper vertex is adjacent to the two lower vertices with different indices. -/
  cross : ∀ i j, i ≠ j → G.Adj (high i) (low j)
  /-- The two distinguished vertices are nonadjacent. -/
  opposite : ¬G.Adj w q

/-- Equality in the incidence count and the motion bound produce all
twelve edges of a three-dimensional cube. -/
theorem cubeTriple_of_good (hb : PairBound G) (hg : q ∈ good G w)
    (hsmall : inward G w q ≤ 3) : Nonempty (CubeTriple G w q) := by
  have hi := le_antisymm hsmall (inward_ge_three hb hg)
  have hu : Fintype.card ↥(upper G w q) = 3 := (Fintype.card_coe _).trans hi
  let f : Fin 3 ≃ ↥(upper G w q) := (Fintype.equivFinOfCardEq hu).symm
  let y (i : Fin 3) := (f i).val
  have hy (i : Fin 3) : y i ∈ upper G w q := (f i).property
  have hyinj : Function.Injective y := fun _ _ h => f.injective (Subtype.ext h)
  choose a ha hmiss using fun i => exists_nonedge hb hg (hy i)
  have hfull (i : Fin 3) (z : V) (hz : z ∈ lower G w q) (hne : z ≠ a i) :
      G.Adj (y i) z := by
    obtain ⟨b, c, hb', hyb, hc, hyc, hbc⟩ := two_common G (upper_common hb hg (hy i))
    have hab : a i ≠ b := fun h => hmiss i (h.symm ▸ hyb)
    have hac : a i ≠ c := fun h => hmiss i (h.symm ▸ hyc)
    have hsub : ({a i, b, c} : Finset V) ⊆ lower G w q := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨ha i, in_lower hb hg (hy i) hb' hyb, in_lower hb hg (hy i) hc hyc⟩
    have hset := eq_of_subset_of_card_le hsub (by simp [lower_card hb hg, hi, hab, hac, hbc])
    rw [← hset, mem_insert, mem_insert, mem_singleton] at hz
    rcases hz with h | rfl | rfl
    · exact (hne h).elim
    · exact hyb
    · exact hyc
  have hainj : Function.Injective a := by
    intro i j hij
    by_contra hne
    obtain ⟨b, c, hb', hyb, hc, hyc, hbc⟩ := two_common G (upper_common hb hg (hy i))
    have hbne : b ≠ a j := fun h => hmiss i ((h.trans hij.symm) ▸ hyb)
    have hcne : c ≠ a j := fun h => hmiss i ((h.trans hij.symm) ▸ hyc)
    exact hbc (middle_unique hb hg (hy i) (hy j) (fun h => hne (hyinj h))
      hb' hyb (hfull j b (in_lower hb hg (hy i) hb' hyb) hbne)
      hc hyc (hfull j c (in_lower hb hg (hy i) hc hyc) hcne))
  exact ⟨⟨a, y, hainj, hyinj,
    fun i => ((mem_lower G w q (a i)).mp (ha i)).1,
    fun i => ((mem_upper G w q (y i)).mp (hy i)).2,
    fun i j h => hfull i (a j) (ha j) (fun hx => h (hainj hx.symm)),
    ((mem_good G w q).mp hg).1⟩⟩

end Cubical.Four

end
end Papers.arxiv_2612_40165
