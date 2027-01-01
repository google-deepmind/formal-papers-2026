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

public import Papers.sandpile_density.PortShellPack
public import Papers.sandpile_density.PortShellAxes
public import Papers.sandpile_density.PortShellIndex

/-!
# The canonical count has no repetitions

The number of nonroots distinguishes the three underlying shapes.
The root and nonroots determine the undecorated core. Its bounding box
recovers its translation and axes. In the case of a decorated square,
the extra site determines the leaf label.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

variable {d : ℕ}

private def countNonroots : AttachmentIndex d → ℕ
  | .bare .. => 3
  | .leaf .. => 4
  | .ladder .. => 7

private theorem card_nonroots (i : AttachmentIndex d) (t : Vertex d) :
    (i.nonroots.image (fun z => z + t)).card = countNonroots i := by
  rw [Finset.card_image_of_injective _ (fun _ _ => add_right_cancel)]
  cases i with
  | bare a b h r hr =>
    rw [AttachmentIndex.nonroots, Finset.card_erase_of_mem hr, sq_card h.ne]
    rfl
  | leaf a b h r hr j =>
    rw [AttachmentIndex.nonroots, Finset.card_erase_of_mem (Finset.mem_insert_of_mem hr),
      ext_card h.ne j hr]
    rfl
  | ladder a b h r hr =>
    rw [AttachmentIndex.nonroots, Finset.card_erase_of_mem hr, lad_card h]
    rfl

private theorem leaf_label {a b : Fin d} (hab : a < b) {r : Vertex d} (hr : r ∈ sq a b)
    {j k : Fin (2 * d - 2)} (t : Vertex d)
    (h : ((AttachmentIndex.leaf a b hab r hr j).nonroots.image (fun z => z + t)) =
      ((AttachmentIndex.leaf a b hab r hr k).nonroots.image (fun z => z + t))) : j = k := by
  let y := sqLeaf a b j (sqOpp a b r)
  have ho := sqOpp_mem hab.ne hr
  have hn : y ∉ sq a b := sqLeaf_out hab.ne j ho
  have hy : y ∈ (AttachmentIndex.leaf a b hab r hr j).nonroots :=
    Finset.mem_erase.mpr ⟨fun e => hn (e.symm ▸ hr), Finset.mem_insert_self _ _⟩
  have hy' := Finset.mem_image_of_mem (fun z => z + t) hy
  rw [h] at hy'
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hy'
  have hzy : z = y := add_right_cancel he
  subst z
  exact sqLeaf_injective hab.ne ho
    ((Finset.mem_insert.mp (Finset.mem_of_mem_erase hz)).resolve_right hn)

/-- Two canonical placements with identical rooted sets coincide, regardless of
which bonds are open. -/
theorem canonical_injective :
    Function.Injective (fun i : AttachmentIndex d × Vertex d =>
      (i.1.root + i.2, i.1.nonroots.image (fun z => z + i.2))) := by
  rintro ⟨i,t⟩ ⟨j,u⟩ he
  have hr : i.root + t = j.root + u := congrArg Prod.fst he
  have hs : i.nonroots.image (fun z => z + t) = j.nonroots.image (fun z => z + u) :=
    congrArg Prod.snd he
  have hc : i.core.image (fun z => z + t) = j.core.image (fun z => z + u) := by
    have B := j.packing.translate u
    rw [← hr, ← hs] at B
    exact (i.packing.translate t).core_unique B
  have hn : countNonroots i = countNonroots j := by
    rw [← card_nonroots i t, ← card_nonroots j u, hs]
  cases i with
  | bare a b h r hr₀ =>
    cases j with
    | bare c e h' s hs₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := sq_axes_unique h h' hc
      have hrs : r = s := add_right_cancel hr
      subst s
      rfl
    | leaf => simp [countNonroots] at hn
    | ladder => simp [countNonroots] at hn
  | leaf a b h r hr₀ k =>
    cases j with
    | bare => simp [countNonroots] at hn
    | leaf c e h' s hs₀ l =>
      obtain ⟨rfl, rfl, rfl⟩ := sq_axes_unique h h' hc
      have hrs : r = s := add_right_cancel hr
      subst s
      have hkl : k = l := leaf_label h hr₀ _ hs
      subst l
      rfl
    | ladder => simp [countNonroots] at hn
  | ladder a b h r hr₀ =>
    cases j with
    | bare => simp [countNonroots] at hn
    | leaf => simp [countNonroots] at hn
    | ladder c e h' s hs₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := lad_axes_unique h h' hc
      have hrs : r = s := add_right_cancel hr
      subst s
      rfl

/-- Every finite set of occurring canonical placements is a family to which
the additive gain bounds apply. No disjointness or indexing hypotheses remain. -/
theorem canonicalFamily {ω : Bond d → Bool} {I : Finset (AttachmentIndex d × Vertex d)}
    (h : ∀ i ∈ I, ω ∈ inducedAttachment (i.1.root + i.2)
      (i.1.nonroots.image (fun z => z + i.2))) :
    AttachmentFamily ω I (fun i => i.1.root + i.2)
      (fun i => i.1.nonroots.image (fun z => z + i.2)) :=
  ⟨fun i _ => ⟨_, i.1.packing.translate i.2⟩, h, canonical_injective.injOn⟩

end Sandpile.Density.Shell

end

end Papers.sandpile_density
