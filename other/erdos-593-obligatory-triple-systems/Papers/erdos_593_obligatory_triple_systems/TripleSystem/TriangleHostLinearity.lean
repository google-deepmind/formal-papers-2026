module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Obligatory Triple Systems: An Alternative Proof and Lean Verification",
Hexagon 2611.00563v1 (2026), https://hexagonmath.org/2611.00563v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/Erdos593-formalization/tree/f4b4f91128d1ba8d65daf3f92fc3a03e5355cad5
Shared proof architecture credited to Eric Li (arXiv:2606.24882).
-/

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.Basic
public import Mathlib.Data.Set.PowersetCard

/-!
# The finite triangle host and its linearity

For a type `κ`, this module constructs the triple system whose vertices are
the two-element finite subsets of `κ`, whose edges are the three-element
finite subsets of `κ`, and where incidence is inclusion.  It establishes only
the finite combinatorial layer: 3-uniformity, simplicity, and linearity.

The Ramsey/Erdős–Rado statement that makes this host uncountably chromatic is
intentionally not assumed or proved here.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace TripleSystem
namespace TriangleHost

/-- The pair-vertices of the triangle host. -/
abbrev Pair (κ : Type u) := Set.powersetCard κ 2

/-- The triangle-edges of the triangle host. -/
abbrev Triangle (κ : Type u) := Set.powersetCard κ 3

/-- The three pair-faces of a triangle. -/
private def faces {κ : Type u} (t : Triangle κ) : Finset (Pair κ) :=
  (t.val.powersetCard 2).attach.map
    { toFun := fun s =>
        ⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩
      inj' := by
        intro a b hab
        apply Subtype.ext
        simpa using congrArg (fun p : Pair κ => p.val) hab }

private theorem mem_faces_iff {κ : Type u}
    (t : Triangle κ) (p : Pair κ) :
    p ∈ faces t ↔ p.val ⊆ t.val := by
  constructor
  · intro hp
    rcases Finset.mem_map.mp hp with ⟨s, hs, hsp⟩
    rw [← hsp]
    exact (Finset.mem_powersetCard.mp s.property).1
  · intro hp
    let s : {s : Finset κ // s ∈ t.val.powersetCard 2} :=
      ⟨p.val, Finset.mem_powersetCard.mpr ⟨hp, p.property⟩⟩
    have hs : s ∈ (t.val.powersetCard 2).attach := Finset.mem_attach _ _
    apply Finset.mem_map.mpr
    refine ⟨s, hs, ?_⟩
    apply Subtype.ext
    rfl

private theorem card_faces {κ : Type u}
    (t : Triangle κ) : (faces t).card = 3 := by
  simp [faces, Finset.card_powersetCard]

private theorem pair_containing_of_mem {κ : Type u}
    (t : Triangle κ) {v : κ} (hv : v ∈ t.val) :
    ∃ p : Pair κ, v ∈ p.val ∧ p.val ⊆ t.val := by
  classical
  rcases Finset.card_eq_three.mp t.property with ⟨a, b, c, hab, hac, hbc, ht⟩
  rw [ht] at hv ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · refine ⟨⟨{v, b}, by simp [hab]⟩, ?_, ?_⟩ <;> simp
  · refine ⟨⟨{a, v}, by simp [hab]⟩, ?_, ?_⟩ <;> simp
  · refine ⟨⟨{a, v}, by simp [hac]⟩, ?_, ?_⟩ <;> simp

/-- The 3-uniform hypergraph of triangles in `κ`, with pair-vertices. -/
def system (κ : Type u) : TripleSystem (Pair κ) (Triangle κ) where
  edgeSet t := {p : Pair κ | p.val ⊆ t.val}
  edge_ncard := by
    intro t
    rw [show {p : Pair κ | p.val ⊆ t.val} = (faces t : Set (Pair κ)) by
      ext p
      exact (mem_faces_iff t p).symm]
    simpa using card_faces t
  simple := by
    intro t u htu
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨p, hvp, hpt⟩ := pair_containing_of_mem t hv
      have hpu : p.val ⊆ u.val := (Set.ext_iff.mp htu p).mp hpt
      exact hpu hvp
    · have ht : t.val.card = 3 := t.property
      have hu : u.val.card = 3 := u.property
      omega

/-- Distinct triangle edges share at most one pair-vertex. -/
theorem linear (κ : Type u) : (system κ).Linear := by
  classical
  intro e f x y hef hxe hxf hye hyf
  change x.val ⊆ e.val at hxe
  change x.val ⊆ f.val at hxf
  change y.val ⊆ e.val at hye
  change y.val ⊆ f.val at hyf
  by_contra hxy
  apply hef
  apply Subtype.ext
  let z := x.val ∪ y.val
  have hze : z ⊆ e.val := Finset.union_subset hxe hye
  have hzf : z ⊆ f.val := Finset.union_subset hxf hyf
  have hx : x.val.card = 2 := x.property
  have hy : y.val.card = 2 := y.property
  have he : e.val.card = 3 := e.property
  have hf : f.val.card = 3 := f.property
  have hzle : z.card ≤ 3 := by
    calc
      z.card ≤ e.val.card := Finset.card_le_card hze
      _ = 3 := he
  have hxle : 2 ≤ z.card := by
    calc
      2 = x.val.card := hx.symm
      _ ≤ z.card := Finset.card_le_card Finset.subset_union_left
  have hz : z.card = 3 := by
    by_contra hne
    have hzle_two : z.card ≤ 2 := by omega
    have hzx : z.card ≤ x.val.card := by omega
    have hzy : z.card ≤ y.val.card := by omega
    have hxz : x.val = z := Finset.eq_of_subset_of_card_le Finset.subset_union_left hzx
    have hyz : y.val = z := Finset.eq_of_subset_of_card_le Finset.subset_union_right hzy
    apply hxy
    apply Subtype.ext
    exact hxz.trans hyz.symm
  have hzeq : z = e.val := by
    apply Finset.eq_of_subset_of_card_le hze
    omega
  have hzfq : z = f.val := by
    apply Finset.eq_of_subset_of_card_le hzf
    omega
  exact hzeq.symm.trans hzfq

end TriangleHost
end TripleSystem
end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
