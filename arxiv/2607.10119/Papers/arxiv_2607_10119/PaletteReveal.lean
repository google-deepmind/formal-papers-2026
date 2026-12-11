module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.Pinning

/-!
# Relabeling hidden colors

Matching revealed boundary colors can be aligned by a permutation that
fixes the visible colors.
-/

namespace Papers.arxiv_2607_10119

public section

variable {C : Type*} [DecidableEq C]

/-- Hide the chosen palette and display all other colors. -/
@[expose] def paletteView (S : Finset C) (a : C) : Option C :=
  if a ∈ S then none else some a

theorem paletteView_perm (S : Finset C) (p : Equiv.Perm C)
    (hp : ∀ x ∉ S, p x = x) (x : C) : paletteView S (p x) = paletteView S x := by
  by_cases hx : x ∈ S
  · have hpx : p x ∈ S := by
      by_contra h
      have he := p.injective (hp (p x) h).symm
      exact h (he ▸ hx)
    simp only [paletteView, hx, hpx, ite_true]
  · rw [hp x hx]

/-- Swapping two colors with the same view fixes all displayed colors. -/
theorem swap_of_same_paletteView (S : Finset C) {a b : C}
    (h : paletteView S a = paletteView S b) :
    ∀ x ∉ S, Equiv.swap a b x = x := by
  intro x hx
  by_cases he : a = b
  · subst b
    simp
  have hmem : a ∈ S ∧ b ∈ S := by
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
      simp_all [paletteView]
  exact Equiv.swap_apply_of_ne_of_ne
    (fun hx' ↦ hx (hx' ▸ hmem.1)) (fun hx' ↦ hx (hx' ▸ hmem.2))

/-- A visible-color-preserving permutation can match two ordered pairs of
distinct colors whose views agree at both positions. -/
theorem exists_paletteView_perm_pair (S : Finset C) {a b c d : C} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : paletteView S a = paletteView S c) (hbd : paletteView S b = paletteView S d) :
    ∃ p : Equiv.Perm C, p a = c ∧ p b = d ∧ ∀ x ∉ S, p x = x := by
  let p := Equiv.swap a c
  have hp := swap_of_same_paletteView S hac
  have ha : p a = c := Equiv.swap_apply_left _ _
  have hb : p b ≠ c := fun h ↦ hab (p.injective (ha.trans h.symm))
  have hview : paletteView S (p b) = paletteView S d :=
    (paletteView_perm S p hp b).trans hbd
  let r := Equiv.swap (p b) d
  have hr := swap_of_same_paletteView S hview
  refine ⟨p.trans r, ?_, Equiv.swap_apply_left _ _, fun x hx ↦ ?_⟩
  · change r (p a) = c
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne hb.symm hcd
  · change r (p x) = x
    rw [hp x hx, hr x hx]

end

end Papers.arxiv_2607_10119
