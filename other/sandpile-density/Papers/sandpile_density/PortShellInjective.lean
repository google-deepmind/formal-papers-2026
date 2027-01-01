module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.PortShellSeparate

/-!
# Infinite connections throughout an attachment

The root can reach infinitely many sites without visiting the nonroots.
An internal open edge propagates that property in the ambient lattice.
First propagate along the core, then attach the leaves.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

open Relation

/-- All vertices of an induced attachment lie in an infinite open component. -/
theorem PackingShape.percolates {d : ℕ} {r : Vertex d} {C S : Finset (Vertex d)}
    {ω : Bond d → Bool} (A : PackingShape r C S) (h : ω ∈ inducedAttachment r S) :
    ∀ x ∈ insert r S, ω ∈ infiniteReach opens Set.univ x := by
  let P (x : Vertex d) := ω ∈ infiniteReach opens Set.univ x
  have hroot : P r := by
    have hr := h.2
    change Set.Infinite {z | ReflTransGen (linked opens ω (S : Set (Vertex d))ᶜ) r z} at hr
    change Set.Infinite {z | ReflTransGen (linked opens ω Set.univ) r z}
    refine Set.Infinite.mono ?_ hr
    intro z hz
    exact ReflTransGen.mono (fun _ _ hstep => ⟨Set.mem_univ _, hstep.2⟩) _ _ hz
  have step (x : Vertex d) (hx : x ∈ C) (y : Vertex d) (hy : y ∈ S)
      (hxy : neighbor x y) (hp : P x) : P y := by
    let e : Bond d := ⟨s(x, y), x, y, rfl, hxy⟩
    have hopen : ω e = true := by
      apply (h.1 e ⟨y, Sym2.mem_mk_right _ _, hy⟩).mpr
      intro z hz
      change z ∈ s(x, y) at hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · by_cases he : z = r
        · exact Or.inr he
        · exact Or.inl (A.contains (Finset.mem_erase.mpr ⟨he,hx⟩))
      · exact Or.inl hy
    have hlink : linked opens ω Set.univ y x := ⟨Set.mem_univ _, e, Sym2.eq_swap, hopen⟩
    change Set.Infinite {z | ReflTransGen (linked opens ω Set.univ) x z} at hp
    change Set.Infinite {z | ReflTransGen (linked opens ω Set.univ) y z}
    exact Set.Infinite.mono (fun _ hz => ReflTransGen.head hlink hz) hp
  have hcore (x : Vertex d) (hx : x ∈ C) : P x := by
    by_cases he : x = r
    · exact he.symm ▸ hroot
    have hx' := Finset.mem_erase.mpr ⟨he,hx⟩
    obtain ⟨z, hz⟩ : ((C.erase r).erase x).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hx', Finset.card_erase_of_mem A.root]
      have hsize := A.robust.1
      omega
    obtain ⟨hzx, hz'⟩ := Finset.mem_erase.mp hz
    have hzr := (Finset.mem_erase.mp hz').1
    refine A.robust.2 z P ?_ r A.root hzr.symm hroot x hx hzx.symm
    intro u hu _ v hv _ huv hp
    by_cases he' : v = r
    · exact he'.symm ▸ hroot
    exact step u hu v (A.contains (Finset.mem_erase.mpr ⟨he',hv⟩)) huv hp
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxS
  · exact hroot
  by_cases hxC : x ∈ C
  · exact hcore x hxC
  obtain ⟨y, hy, i, hi, hrest⟩ := A.parent x hxS hxC
  have hyC := Finset.mem_of_mem_erase hy
  exact step y hyC x hxS ⟨i, by omega, fun j hj => (hrest j hj).symm⟩ (hcore y hyC)

end Sandpile.Density.Shell

end

end Papers.sandpile_density
