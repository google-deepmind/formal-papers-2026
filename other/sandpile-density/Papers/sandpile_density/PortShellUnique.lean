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

public import Papers.sandpile_density.PortClusterDegree

/-!
# Uniqueness of the root of a fixed core

A simple open ray starting at a nonroot must either visit a different core
vertex or enter an attached leaf. In the latter case its second step would
immediately revisit its starting vertex.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

private theorem induced_step {d : ℕ} {ω : Bond d → Bool} {r u v : Vertex d}
    {S : Finset (Vertex d)} {U : Set (Vertex d)}
    (ha : ω ∈ inducedAttachment r S) (hu : u ∈ S) (h : linked opens ω U u v) :
    v ∈ insert r S ∧ neighbor u v := by
  obtain ⟨e, he, hop⟩ := h.2
  have hu' : u ∈ e.val := by rw [he]; exact Sym2.mem_mk_left _ _
  have hv' : v ∈ e.val := by rw [he]; exact Sym2.mem_mk_right _ _
  have hint := (ha.1 e ⟨u, hu', hu⟩).mp hop
  refine ⟨Finset.mem_insert.mpr (hint v hv').symm, ?_⟩
  obtain ⟨a, b, hab, hadj⟩ := e.property
  rcases Sym2.eq_iff.mp (hab.symm.trans he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj
  · obtain ⟨i, hi, hrest⟩ := hadj
    exact ⟨i, by omega, fun j hj => (hrest j hj).symm⟩

/-- Two induced attachments on the same core have the same root when
every decoration of the first core has at most one neighbour in the shape. -/
theorem induced_root_unique {d : ℕ} {ω : Bond d → Bool} {r r' : Vertex d}
    {C S T : Finset (Vertex d)}
    (hr : r ∈ C) (hr' : r' ∈ C) (hc : C.erase r ⊆ S) (hc' : C.erase r' ⊆ T)
    (hleaf : ∀ l ∈ S, l ∉ C → ∀ x ∈ insert r S, neighbor l x →
      ∀ y ∈ insert r S, neighbor l y → x = y)
    (ha : ω ∈ inducedAttachment r S) (hb : ω ∈ inducedAttachment r' T) : r = r' := by
  by_contra hne
  obtain ⟨x, hx, hinj, step⟩ :=
    (infiniteReach_iff_ray opens (T : Set (Vertex d))ᶜ r' ω).mp hb.2
  subst r'
  have h0 : x 0 ∈ S := hc (Finset.mem_erase.mpr ⟨Ne.symm hne, hr'⟩)
  obtain ⟨h1, h01⟩ := induced_step ha h0 (step 0)
  have hout : x 1 ∉ C := fun h =>
    (step 0).1 (hc' (Finset.mem_erase.mpr ⟨hinj.ne (by decide : (1 : ℕ) ≠ 0), h⟩))
  have hs : x 1 ∈ S := (Finset.mem_insert.mp h1).resolve_left fun he => hout (he ▸ hr)
  obtain ⟨h2, h12⟩ := induced_step ha hs (step 1)
  have h10 : neighbor (x 1) (x 0) := by
    change neighbor (x 0) (x 1) at h01
    obtain ⟨i, hi, hrest⟩ := h01
    exact ⟨i, by omega, fun j hj => (hrest j hj).symm⟩
  exact hinj.ne (by decide : (0 : ℕ) ≠ 2)
    (hleaf (x 1) hs hout (x 0) (Finset.mem_insert_of_mem h0) h10 (x 2) h2 h12)

end Sandpile.Density.Shell

end

end Papers.sandpile_density
