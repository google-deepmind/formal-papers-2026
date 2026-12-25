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
# Uniqueness of the axes and translation of a core

A translated rectangle has least vertex `1 + t` in the coordinatewise
order. Its greatest vertex determines its width in every direction.
A square has two equal nontrivial widths, so we list its axes in increasing
order. A ladder's longer direction determines its first axis.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

variable {d : ℕ} {a b a' b' : Fin d} {t u : Vertex d}

private theorem rect_bounds {C D : Finset (Vertex d)} {w v : Fin d → ℕ}
    (hw : ∀ k, 2 ≤ w k)
    (hC : ∀ x, x ∈ C ↔ interior w x) (hD : ∀ y, y ∈ D ↔ interior v y)
    (h : C.image (fun x => x + t) = D.image (fun x => x + u)) (k : Fin d) :
    u k ≤ t k ∧ (w k : ℤ) + t k ≤ (v k : ℤ) + u k := by
  have bounds (x : Vertex d) (hx : interior w x) :
      u k < x k + t k ∧ x k + t k < (v k : ℤ) + u k := by
    have hm : x + t ∈ D.image (fun z => z+u) := by
      rw [← h]
      exact Finset.mem_image.mpr ⟨x, (hC x).mpr hx, rfl⟩
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hm
    have he := congrFun heq k
    simp only [Pi.add_apply] at he
    have hb := (hD y).mp hy k
    omega
  have hlo := (bounds (fun _ => 1) (fun i => by have := hw i; dsimp; omega)).1
  have hhi := (bounds (fun i => (w i : ℤ) - 1) (fun i => by have := hw i; dsimp; omega)).2
  omega

private theorem rect_unique {C D : Finset (Vertex d)} {n : ℕ}
    (hC : ∀ x, x ∈ C ↔ interior (rectW a b n) x)
    (hD : ∀ y, y ∈ D ↔ interior (rectW a' b' n) y)
    (h : C.image (fun x => x + t) = D.image (fun x => x + u)) :
    t = u ∧ rectW a b n = rectW a' b' n := by
  have h₁ := rect_bounds (fun k => by unfold rectW; omega) hC hD h
  have h₂ := rect_bounds (fun k => by unfold rectW; omega) hD hC h.symm
  constructor
  · funext k
    exact le_antisymm (h₂ k).1 (h₁ k).1
  · funext k
    have := h₁ k
    have := h₂ k
    omega

/-- Sorting the two axes rules out the sole symmetry of the square's axis list. -/
theorem sq_axes_unique (hab : a < b) (hab' : a' < b')
    (h : (sq a b).image (fun x => x + t) = (sq a' b').image (fun x => x + u)) :
    a = a' ∧ b = b' ∧ t = u := by
  obtain ⟨ht, hw⟩ := rect_unique (fun _ => sq_iff_interior hab.ne)
    (fun _ => sq_iff_interior hab'.ne) h
  have ha : a = a' ∨ a = b' := by
    by_cases h₁ : a = a'
    · exact Or.inl h₁
    right
    by_contra h₂
    have := congrFun hw a
    simp [rectW, hab.ne, h₁, h₂] at this
  have hb : b = a' ∨ b = b' := by
    by_cases h₁ : b = a'
    · exact Or.inl h₁
    right
    by_contra h₂
    have := congrFun hw b
    simp [rectW, Ne.symm hab.ne, h₁, h₂] at this
  exact ⟨by omega, by omega, ht⟩

/-- The two unequal widths determine the ordered axes of the ladder. -/
theorem lad_axes_unique (hab : a ≠ b) (hab' : a' ≠ b')
    (h : (lad a b).image (fun x => x + t) = (lad a' b').image (fun x => x + u)) :
    a = a' ∧ b = b' ∧ t = u := by
  obtain ⟨ht, hw⟩ := rect_unique (fun _ => lad_iff_interior hab)
    (fun _ => lad_iff_interior hab') h
  have ha : a = a' := by
    by_contra h₁
    have := congrFun hw a
    simp only [rectW, ite_true, ite_eq_right hab, ite_eq_right h₁] at this
    split at this <;> omega
  have hb : b = b' := by
    by_contra h₂
    have := congrFun hw b
    have h₁ : b ≠ a' := ha ▸ Ne.symm hab
    simp [rectW, Ne.symm hab, h₁, h₂] at this
  exact ⟨ha, hb, ht⟩

end Sandpile.Density.Shell

end

end Papers.sandpile_density
