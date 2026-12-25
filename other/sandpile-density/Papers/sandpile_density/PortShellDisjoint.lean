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
public import Papers.sandpile_density.PortShellUnique

/-!
# Disjoint gains for induced attachments

Every nonroot in a qualifying attachment has its open neighbours inside
that attachment. A second core cannot enter through a leaf, since each
of its vertices has at least two neighbours in the core. Delete the
first root in the second core and propagate membership in the first
core. This gives containment. A third vertex distinct from both roots
allows the same argument with the roles reversed.

This proof works for arbitrary cores which remain connected after deletion
of a single site, with any number of leaves attached to nonroots.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell


variable {d : ℕ} {ω : Bond d → Bool} {r t x y : Vertex d}
  {C D S T : Finset (Vertex d)}

open scoped Classical in
private theorem adjDistinct (h : neighbor x y) : x ≠ y := by
  rintro rfl
  obtain ⟨i, hi, _⟩ := h
  simp at hi

open scoped Classical in
/-- At least one vertex of the core differs from both chosen sites. -/
private theorem thirdSite (hc : RobustCore C) (x y : Vertex d) :
    ∃ z ∈ C, z ≠ x ∧ z ≠ y := by
  by_contra! h
  have hs : C ⊆ ({x, y} : Finset (Vertex d)) := by
    intro z hz
    by_cases hzx : z = x
    · simp [hzx]
    · simp [h z hz hzx]
  have hu := Finset.card_le_card hs
  have hl := hc.1
  by_cases he : x = y
  · simp [he] at hu
    omega
  · simp [he] at hu
    omega

open scoped Classical in
/-- A vertex of a core has a neighbour other than any prescribed site.
Otherwise deletion of that site would isolate the vertex. -/
private theorem avoidSite (hc : RobustCore C) (hx : x ∈ C) (y : Vertex d) :
    ∃ z ∈ C, z ≠ y ∧ neighbor x z := by
  have aux (w : Vertex d) (hxw : x ≠ w) : ∃ z ∈ C, z ≠ w ∧ neighbor x z := by
    by_contra! hiso
    obtain ⟨z, hz, hzx, hzw⟩ := thirdSite hc x w
    apply hzx
    refine hc.2 w (· = x) ?_ x hx hxw rfl z hz hzw
    intro a _ _ b hb hbw hab hax
    subst a
    exact (hiso b hb hbw hab).elim
  by_cases hxy : x = y
  · obtain ⟨w, _, hwx, _⟩ := thirdSite hc x y
    obtain ⟨z, hz, _, hxz⟩ := aux w hwx.symm
    exact ⟨z, hz, hxy ▸ (adjDistinct hxz).symm, hxz⟩
  · exact aux y hxy

namespace PackingShape

open scoped Classical in
private theorem core_mem (A : PackingShape r C S) (hx : x ∈ C) : x ∈ insert r S := by
  by_cases he : x = r
  · exact Finset.mem_insert.mpr (.inl he)
  · exact Finset.mem_insert_of_mem (A.contains (Finset.mem_erase.mpr ⟨he, hx⟩))

open scoped Classical in
/-- The nonroots and the root determine the underlying core even before
sampling any bond states. Every vertex of the core has two distinct
neighbours in the shape, whereas a leaf has just one. -/
theorem core_unique (A : PackingShape r C S) (B : PackingShape r D S) : C = D := by
  have aux {U V : Finset (Vertex d)} (X : PackingShape r U S)
      (Y : PackingShape r V S) : U ⊆ V := by
    intro x hx
    by_cases hxr : x = r
    · exact hxr.symm ▸ Y.root
    have hs := X.contains (Finset.mem_erase.mpr ⟨hxr, hx⟩)
    by_contra hv
    obtain ⟨y, hy, _, hxy⟩ := avoidSite X.robust hx x
    obtain ⟨z, hz, hzy, hxz⟩ := avoidSite X.robust hx y
    exact hzy (Y.leaf x hs hv z (X.core_mem hz) hxz y (X.core_mem hy) hxy)
  exact Finset.Subset.antisymm (aux A B) (aux B A)

open scoped Classical in
private theorem nonroot_ne (A : PackingShape r C S) (hx : x ∈ S) : x ≠ r :=
  fun h => A.off (h ▸ hx)

open scoped Classical in
/-- An open bond forced by the second attachment cannot leave the first one
from a nonroot. This uses the prescribed states of the *same* unordered bond. -/
private theorem forceNeighbor
    (ha : ω ∈ inducedAttachment r S) (hb : ω ∈ inducedAttachment t T)
    (hx : x ∈ S) (hx' : x ∈ insert t T) (hy' : y ∈ insert t T)
    (hxy : neighbor x y) : y ∈ insert r S := by
  let e : Bond d := ⟨s(x, y), x, y, rfl, hxy⟩
  have ht : ∃ z ∈ e.val, z ∈ T := by
    rcases Finset.mem_insert.mp hx' with hxt | h
    · have hyt : y ≠ t := fun he => adjDistinct hxy (hxt.trans he.symm)
      exact ⟨y, Sym2.mem_mk_right _ _, (Finset.mem_insert.mp hy').resolve_left hyt⟩
    · exact ⟨x, Sym2.mem_mk_left _ _, h⟩
  have hopen : ω e = true := by
    apply (hb.1 e ht).mpr
    intro z hz
    change z ∈ s(x, y) at hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact (Finset.mem_insert.mp hx').symm
    · exact (Finset.mem_insert.mp hy').symm
  have hi := (ha.1 e ⟨x, Sym2.mem_mk_left _ _, hx⟩).mp hopen
  exact Finset.mem_insert.mpr (hi y (Sym2.mem_mk_right _ _)).symm

open scoped Classical in
/-- A degree-one decoration cannot be a vertex of any qualifying core. -/
private theorem notLeaf (A : PackingShape r C S) (B : PackingShape t D T)
    (ha : ω ∈ inducedAttachment r S) (hb : ω ∈ inducedAttachment t T)
    (hx : x ∈ S) (hxd : x ∈ D) : x ∈ C := by
  by_contra hxc
  obtain ⟨y, hy, _, hxy⟩ := avoidSite B.robust hxd x
  obtain ⟨z, hz, hzy, hxz⟩ := avoidSite B.robust hxd y
  have hya := forceNeighbor ha hb hx (B.core_mem hxd) (B.core_mem hy) hxy
  have hza := forceNeighbor ha hb hx (B.core_mem hxd) (B.core_mem hz) hxz
  exact hzy (A.leaf x hx hxc z hza hxz y hya hxy)

open scoped Classical in
/-- Deleting the first root forces the entire second core into the first. -/
private theorem trapped (A : PackingShape r C S) (B : PackingShape t D T)
    (ha : ω ∈ inducedAttachment r S) (hb : ω ∈ inducedAttachment t T)
    (hx : x ∈ S) (hxd : x ∈ D) : D ⊆ C := by
  intro z hz
  by_cases hzr : z = r
  · exact hzr.symm ▸ A.root
  refine B.robust.2 r (· ∈ C) ?_ x hxd (A.nonroot_ne hx)
    (A.notLeaf B ha hb hx hxd) z hz hzr
  intro u hu hur v hv hvr huv huc
  have huS := A.contains (Finset.mem_erase.mpr ⟨hur, huc⟩)
  have hvS := forceNeighbor ha hb huS (B.core_mem hu) (B.core_mem hv) huv
  exact A.notLeaf B ha hb ((Finset.mem_insert.mp hvS).resolve_left hvr) hv

open scoped Classical in
private theorem same_core (A : PackingShape r C S) (B : PackingShape t D T)
    (ha : ω ∈ inducedAttachment r S) (hb : ω ∈ inducedAttachment t T)
    (hx : x ∈ S) (hxd : x ∈ D) : C = D := by
  have hdc := A.trapped B ha hb hx hxd
  obtain ⟨z, hzd, hzt, _⟩ := thirdSite B.robust t r
  have hzT := B.contains (Finset.mem_erase.mpr ⟨hzt, hzd⟩)
  exact Finset.Subset.antisymm (B.trapped A hb ha hzT (hdc hzd)) hdc

open scoped Classical in
/-- When both core and root coincide, the open bonds at the other core
vertices determine all the leaves. -/
private theorem same_decoration (A : PackingShape r C S) (B : PackingShape r C T)
    (ha : ω ∈ inducedAttachment r S) (hb : ω ∈ inducedAttachment r T) : S ⊆ T := by
  intro z hz
  have hzr := A.nonroot_ne hz
  by_cases hzc : z ∈ C
  · exact B.contains (Finset.mem_erase.mpr ⟨hzr, hzc⟩)
  obtain ⟨y, hy, hzy⟩ := A.parent z hz hzc
  obtain ⟨i, hi, hg⟩ := hzy
  have hyz : neighbor y z := ⟨i, by omega, fun j hj => (hg j hj).symm⟩
  have ht := forceNeighbor hb ha (B.contains hy)
    (Finset.mem_insert_of_mem (A.contains hy)) (Finset.mem_insert_of_mem hz) hyz
  exact (Finset.mem_insert.mp ht).resolve_left hzr

open scoped Classical in
private theorem same_of_meet_core (A : PackingShape r C S) (B : PackingShape t D T)
    (ha : ω ∈ inducedAttachment r S) (hb : ω ∈ inducedAttachment t T)
    (hx : x ∈ S) (hxd : x ∈ D) : (r, S) = (t, T) := by
  have he := A.same_core B ha hb hx hxd
  subst D
  have hr := induced_root_unique A.root B.root A.contains B.contains A.leaf ha hb
  subst t
  have hst := Finset.Subset.antisymm (A.same_decoration B ha hb) (B.same_decoration A hb ha)
  rw [hst]

open scoped Classical in
/-- If a nonroot of the first attachment appears anywhere in the second,
the rooted attachments coincide. A common leaf forces a common parent. -/
theorem eq_of_meet (A : PackingShape r C S) (B : PackingShape t D T)
    (ha : ω ∈ inducedAttachment r S) (hb : ω ∈ inducedAttachment t T)
    (hx : x ∈ S) (hxb : x ∈ insert t T) : (r, S) = (t, T) := by
  by_cases hxd : x ∈ D
  · exact A.same_of_meet_core B ha hb hx hxd
  have hxT : x ∈ T := (Finset.mem_insert.mp hxb).resolve_left (fun h => hxd (h.symm ▸ B.root))
  by_cases hxc : x ∈ C
  · exact (B.same_of_meet_core A hb ha hxT hxc).symm
  obtain ⟨y, hy, hxy⟩ := A.parent x hx hxc
  obtain ⟨z, hz, hxz⟩ := B.parent x hxT hxd
  have hza := forceNeighbor ha hb hx hxb (Finset.mem_insert_of_mem (B.contains hz)) hxz
  have hzy := A.leaf x hx hxc z hza hxz y (Finset.mem_insert_of_mem (A.contains hy)) hxy
  exact A.same_of_meet_core B ha hb (A.contains hy) (hzy ▸ Finset.mem_of_mem_erase hz)

open scoped Classical in
/-- Distinct induced attachments can intersect only at their roots. -/
theorem disjoint_full (A : PackingShape r C S) (B : PackingShape t D T)
    (ha : ω ∈ inducedAttachment r S) (hb : ω ∈ inducedAttachment t T)
    (hne : (r, S) ≠ (t, T)) : Disjoint S (insert t T) :=
  Finset.disjoint_left.mpr fun _ hx hx' => hne (A.eq_of_meet B ha hb hx hx')

open scoped Classical in
/-- Both the sets of nonroots and the sets of open internal bonds are disjoint.
Hence masses, stable capacities and internal edge counts can be added. -/
theorem disjoint (A : PackingShape r C S) (B : PackingShape t D T)
    (ha : ω ∈ inducedAttachment r S) (hb : ω ∈ inducedAttachment t T)
    (hne : (r, S) ≠ (t, T)) :
    Disjoint S T ∧ Disjoint (internal r S) (internal t T) := by
  have h := Finset.disjoint_left.mp (A.disjoint_full B ha hb hne)
  refine ⟨Finset.disjoint_left.mpr (fun x hx hy => h hx (Finset.mem_insert_of_mem hy)),
    Set.disjoint_left.mpr ?_⟩
  intro e he hf
  obtain ⟨x, y, hexy, hxy⟩ := e.property
  have hx : x ∈ e.val := by rw [hexy]; exact Sym2.mem_mk_left _ _
  have hy : y ∈ e.val := by rw [hexy]; exact Sym2.mem_mk_right _ _
  have ex := (he x hx).resolve_left (fun hxs => h hxs (Finset.mem_insert.mpr (hf x hx).symm))
  have ey := (he y hy).resolve_left (fun hys => h hys (Finset.mem_insert.mpr (hf y hy).symm))
  exact adjDistinct hxy (ex.trans ey.symm)

end PackingShape

end Sandpile.Density.Shell

end

end Papers.sandpile_density
