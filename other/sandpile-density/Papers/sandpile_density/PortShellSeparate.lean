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

public import Papers.sandpile_density.PortShellComparable

/-!
# Cores and leaves of lattice attachments

Deleting any vertex leaves the core connected. All sites outside the core
are leaves attached at nonroot sites. Both properties are invariant under
lattice translations.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

/-- The nonroots `S` contain the core `C` minus its root `r`, with possibly
some leaves. Each leaf has a unique neighbour in the whole attachment. -/
structure PackingShape {d : ℕ} (r : Vertex d) (C S : Finset (Vertex d)) : Prop where
  robust : RobustCore C
  root : r ∈ C
  off : r ∉ S
  contains : C.erase r ⊆ S
  leaf : ∀ l ∈ S, l ∉ C → ∀ x ∈ insert r S, neighbor l x → ∀ y ∈ insert r S, neighbor l y → x = y
  parent : ∀ l ∈ S, l ∉ C → ∃ x ∈ C.erase r, neighbor l x

variable {d : ℕ} {a b : Fin d} {r : Vertex d} {C S : Finset (Vertex d)}

private theorem neighbor_shift (x y t : Vertex d) :
    neighbor (x + t) (y + t) ↔ neighbor x y := by
  simp only [neighbor, Pi.add_apply, add_sub_add_right_eq_sub, add_left_inj]

theorem RobustCore.translate (h : RobustCore C) (t : Vertex d) :
    RobustCore (C.image (fun z => z + t)) := by
  constructor
  · rw [Finset.card_image_of_injective C (fun _ _ => add_right_cancel)]
    exact h.1
  intro u P hP x hx hxu hpx y hy hyu
  obtain ⟨x, hx₀, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y, hy₀, rfl⟩ := Finset.mem_image.mp hy
  refine h.2 (u - t) (fun z => P (z + t)) ?_ x hx₀
    (fun e => hxu (eq_sub_iff_add_eq.mp e)) hpx y hy₀ (fun e => hyu (eq_sub_iff_add_eq.mp e))
  intro i hi hin j hj hjn hij
  exact hP _ (Finset.mem_image_of_mem _ hi) (fun e => hin (eq_sub_iff_add_eq.mpr e))
    _ (Finset.mem_image_of_mem _ hj) (fun e => hjn (eq_sub_iff_add_eq.mpr e))
    ((neighbor_shift _ _ _).mpr hij)

theorem PackingShape.translate (h : PackingShape r C S) (t : Vertex d) :
    PackingShape (r + t) (C.image (fun z => z + t)) (S.image (fun z => z + t)) := by
  refine ⟨h.robust.translate t, Finset.mem_image_of_mem _ h.root, ?_, ?_, ?_, ?_⟩
  · simpa only [Finset.mem_image, add_left_inj, exists_eq_right] using h.off
  · intro x hx
    obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨x, hx₀, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (h.contains (Finset.mem_erase.mpr
      ⟨fun e => hne (congrArg (fun z => z + t) e), hx₀⟩))
  · intro l hl hn x hx hlx y hy hly
    obtain ⟨l, hl₀, rfl⟩ := Finset.mem_image.mp hl
    have hc : l ∉ C := fun e => hn (Finset.mem_image_of_mem _ e)
    have hs : insert (r + t) (S.image (fun z => z + t)) = (insert r S).image (fun z => z + t) :=
      by rw [Finset.image_insert]
    rw [hs] at hx hy
    obtain ⟨x, hx₀, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy₀, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg (fun z => z + t) (h.leaf l hl₀ hc x hx₀ ((neighbor_shift _ _ _).mp hlx)
      y hy₀ ((neighbor_shift _ _ _).mp hly))
  · intro l hl hn
    obtain ⟨l, hl₀, rfl⟩ := Finset.mem_image.mp hl
    have hc : l ∉ C := fun e => hn (Finset.mem_image_of_mem _ e)
    obtain ⟨x, hx, hxl⟩ := h.parent l hl₀ hc
    obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
    exact ⟨x + t, Finset.mem_erase.mpr ⟨fun e => hne (add_right_cancel e),
      Finset.mem_image_of_mem _ hx⟩, (neighbor_shift _ _ _).mpr hxl⟩

private theorem packingShape_core (h : RobustCore C) (hr : r ∈ C) :
    PackingShape r C (C.erase r) := by
  refine ⟨h, hr, Finset.notMem_erase _ _, Finset.Subset.refl _, ?_, ?_⟩
  · intro l hl hn
    exact (hn (Finset.mem_of_mem_erase hl)).elim
  · intro l hl hn
    exact (hn (Finset.mem_of_mem_erase hl)).elim

theorem packingShape_sq (hab : a ≠ b) (hr : r ∈ sq a b) :
    PackingShape r (sq a b) ((sq a b).erase r) :=
  packingShape_core (sq_robust hab) hr

theorem packingShape_lad (hab : a ≠ b) (hr : r ∈ lad a b) :
    PackingShape r (lad a b) ((lad a b).erase r) :=
  packingShape_core (lad_robust hab) hr

private theorem neighbor_rev {x y : Vertex d} (h : neighbor x y) : neighbor y x := by
  obtain ⟨i, hi, hrest⟩ := h
  exact ⟨i, by omega, fun j hj => (hrest j hj).symm⟩

private theorem neighbor_ne {x y : Vertex d} (h : neighbor x y) : x ≠ y := by
  obtain ⟨i, hi, _⟩ := h
  rintro rfl
  simp at hi

/-- The extra site is adjacent to the corner opposite the root. Any
other neighbour in the core would violate `sq_neighbor_unique`. -/
theorem packingShape_ext (hab : a ≠ b) (j : Fin (2 * d - 2)) (hr : r ∈ sq a b) :
    PackingShape r (sq a b) ((insert (sqLeaf a b j (sqOpp a b r)) (sq a b)).erase r) := by
  let v := sqOpp a b r
  let z := sqLeaf a b j v
  have hv : v ∈ sq a b := sqOpp_mem hab hr
  have hz : z ∉ sq a b := sqLeaf_out hab j hv
  have hadj : neighbor z v := neighbor_rev (sqLeaf_adj hab j hv)
  have heq : insert r ((insert z (sq a b)).erase r) = insert z (sq a b) :=
    Finset.insert_erase (Finset.mem_insert_of_mem hr)
  refine ⟨sq_robust hab, hr, Finset.notMem_erase _ _, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_insert_of_mem hx⟩
  · intro l hl hn x hx hlx y hy hly
    have hlz : l = z := (Finset.mem_insert.mp (Finset.mem_of_mem_erase hl)).resolve_right hn
    subst l
    rw [heq] at hx hy
    exact sq_neighbor_unique hab
      ((Finset.mem_insert.mp hx).resolve_left (neighbor_ne hlx).symm)
      ((Finset.mem_insert.mp hy).resolve_left (neighbor_ne hly).symm)
      hz (neighbor_rev hlx) (neighbor_rev hly)
  · intro l hl hn
    have hlz : l = z := (Finset.mem_insert.mp (Finset.mem_of_mem_erase hl)).resolve_right hn
    exact ⟨v, Finset.mem_erase.mpr ⟨sqOpp_ne hab hr, hv⟩, hlz.symm ▸ hadj⟩

end Sandpile.Density.Shell

end

end Papers.sandpile_density
