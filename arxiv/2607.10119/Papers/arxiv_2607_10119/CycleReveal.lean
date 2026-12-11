module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.EdgePinning
public import Papers.arxiv_2607_10119.ChordalReveal
public import PaperLib.Combinatorics.SimpleGraph.PathCycleSubgraph
import Mathlib.Tactic

/-!
# The two reveal cases for a pinned cycle

A nonempty reveal gives a chordal induced subgraph, and an empty reveal retains
the same cycle over a smaller palette.
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph

variable {V C : Type*} [DecidableEq C] {G : SimpleGraph V}

/-- Revealing colors on a coloring whose two endpoint colors are prescribed. -/
@[expose] def revealEdgeOutside {u v : V} {ξ ζ : C} (S : Finset C)
    (σ : EdgePinnedColoring G u v ξ ζ) : V → Option C :=
  revealOutside S σ.val

theorem cycle_induce_isChordal_of_proper {n : ℕ} (hn : 1 ≤ n) {U : Set (Fin n)}
    (hU : U ≠ Set.univ) : ((cycleGraph n).induce U).IsChordal := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, w ∉ U := by
    by_contra! h
    exact hU (Set.eq_univ_iff_forall.mpr h)
  obtain ⟨iso⟩ := cycleGraph_induce_compl_singleton_iso_pathGraph hn w
  have hsub : U ⊆ ({w}ᶜ : Set (Fin n)) := fun x hx ↦
    Set.mem_compl_singleton_iff.mpr (fun he ↦ hw (he ▸ hx))
  exact ((isAcyclic_pathGraph (n - 1)).embedding
    (((cycleGraph n).induceHomOfLE hsub).trans iso.toEmbedding)).isChordal

/-- The fixed edge-pin form is compatible with the general pinned reveal equivalence. -/
noncomputable def edgePinnedRevealEquiv {u v : V} (huv : u ≠ v) {ξ ζ : C} (hξζ : ξ ≠ ζ)
    (S : Finset C) (σ : EdgePinnedColoring G u v ξ ζ) :
    {τ : EdgePinnedColoring G u v ξ ζ // revealEdgeOutside S τ = revealEdgeOutside S σ} ≃
      PinnedColoring (revealPinSet {u, v} S (edgePinnedColoringEquiv u v huv ξ ζ hξζ σ).val)
        (revealPinColoring {u, v} S (edgePinnedColoringEquiv u v huv ξ ζ hξζ σ).val) :=
  let a := edgePinnedColoringEquiv (G := G) u v huv ξ ζ hξζ
  (a.subtypeEquiv (fun x ↦ by
    change revealOutside S x.val = revealOutside S σ.val ↔
      revealOutside S (a x).val = revealOutside S (a σ).val
    simp only [a, edgePinnedColoringEquiv_val])).trans (pinnedRevealEquiv S (a σ))

theorem edgePinnedReveal_lifted_eq_iff {u v : V} (huv : u ≠ v) {ξ ζ : C} (hξζ : ξ ≠ ζ)
    (S : Finset C) (σ : EdgePinnedColoring G u v ξ ζ) (T : Finset S)
    (x y : {τ : EdgePinnedColoring G u v ξ ζ // revealEdgeOutside S τ = revealEdgeOutside S σ}) :
    revealEdgeOutside (liftedPalette T) x.val = revealEdgeOutside (liftedPalette T) y.val ↔
      revealPinnedOutside T (edgePinnedRevealEquiv huv hξζ S σ x) =
        revealPinnedOutside T (edgePinnedRevealEquiv huv hξζ S σ y) := by
  let a := edgePinnedColoringEquiv (G := G) u v huv ξ ζ hξζ
  let lift (z : {τ : EdgePinnedColoring G u v ξ ζ //
      revealEdgeOutside S τ = revealEdgeOutside S σ}) :
      {τ // revealPinnedOutside S τ = revealPinnedOutside S (a σ)} :=
    ⟨a z.val, by simpa only [revealPinnedOutside, revealEdgeOutside, a, edgePinnedColoringEquiv_val]
      using z.property⟩
  have heq (z : {τ : EdgePinnedColoring G u v ξ ζ //
      revealEdgeOutside S τ = revealEdgeOutside S σ}) :
      edgePinnedRevealEquiv huv hξζ S σ z = pinnedRevealEquiv S (a σ) (lift z) := by
    rw [edgePinnedRevealEquiv]
    rfl
  rw [heq, heq, ← pinnedReveal_lifted_eq_iff]
  simp only [revealEdgeOutside, revealPinnedOutside, lift, a, edgePinnedColoringEquiv_val]

omit [DecidableEq C] in
/-- If a color class is empty, no vertex uses that color. -/
theorem color_ne_of_empty_class (σ : G.Coloring C) (c : C) (h : σ.colorClass c = ∅)
    (w : V) : σ w ≠ c := by
  intro he
  have hm : w ∈ σ.colorClass c := he
  rw [h] at hm
  exact hm

variable [Fintype C]

theorem revealEdgeOutside_erase_eq_iff {u v : V} {ξ ζ : C}
    (c : C) (x y : EdgePinnedColoring G u v ξ ζ) :
    revealEdgeOutside (Finset.univ.erase c) x = revealEdgeOutside (Finset.univ.erase c) y ↔
      x.val.colorClass c = y.val.colorClass c := by
  have hval (σ : EdgePinnedColoring G u v ξ ζ) (w : V) :
      revealEdgeOutside (Finset.univ.erase c) σ w = if σ.val w = c then some c else none := by
    by_cases h : σ.val w = c <;> simp [revealEdgeOutside, revealOutside, Finset.mem_erase, h]
  constructor
  · intro h
    ext w
    have he := congrFun h w
    rw [hval, hval] at he
    change x.val w = c ↔ y.val w = c
    by_cases hx : x.val w = c <;> by_cases hy : y.val w = c <;> simp_all
  · intro h
    funext w
    have he : x.val w = c ↔ y.val w = c := Set.ext_iff.mp h w
    simp only [hval, he]

/-- The surviving colors for an empty reveal omit the revealed color. -/
abbrev eraseColorPalette (c : C) := (Finset.univ : Finset C).erase c

private theorem edgeFiber_ne_of_empty {u v : V} {ξ ζ : C} (c : C)
    (σ : EdgePinnedColoring G u v ξ ζ) (h : σ.val.colorClass c = ∅)
    (τ : {τ : EdgePinnedColoring G u v ξ ζ //
      revealEdgeOutside (eraseColorPalette c) τ = revealEdgeOutside (eraseColorPalette c) σ})
    (w : V) : τ.val.val w ≠ c :=
  color_ne_of_empty_class τ.val.val c ((revealEdgeOutside_erase_eq_iff c τ.val σ).mp τ.property
    |>.trans h) w

/-- With an empty revealed color class, the graph and pins stay the same. -/
def emptyEdgeRevealEquiv {u v : V} {ξ ζ : C} (c : C)
    (σ : EdgePinnedColoring G u v ξ ζ) (h : σ.val.colorClass c = ∅)
    (hξ : ξ ∈ eraseColorPalette c) (hζ : ζ ∈ eraseColorPalette c) :
    {τ : EdgePinnedColoring G u v ξ ζ //
      revealEdgeOutside (eraseColorPalette c) τ = revealEdgeOutside (eraseColorPalette c) σ} ≃
      EdgePinnedColoring G u v (⟨ξ, hξ⟩ : eraseColorPalette c) ⟨ζ, hζ⟩ where
  toFun τ := ⟨SimpleGraph.Coloring.mk (fun w ↦ ⟨τ.val.val w,
    Finset.mem_erase.mpr ⟨edgeFiber_ne_of_empty c σ h τ w, Finset.mem_univ _⟩⟩) (by
      intro a b heq hcol
      exact τ.val.val.valid heq (congrArg Subtype.val hcol)),
    Subtype.ext τ.val.property.1, Subtype.ext τ.val.property.2⟩
  invFun τ := ⟨⟨SimpleGraph.Coloring.mk (fun w ↦ (τ.val w).val) (by
      intro a b heq hcol
      exact τ.val.valid heq (Subtype.ext hcol)),
    congrArg Subtype.val τ.property.1, congrArg Subtype.val τ.property.2⟩, by
      apply (revealEdgeOutside_erase_eq_iff c _ σ).mpr
      rw [h]
      ext w
      exact iff_of_false (Finset.mem_erase.mp (τ.val w).property).1 (by simp)⟩
  left_inv τ := by
    apply Subtype.ext
    apply Subtype.ext
    apply RelHom.ext
    intro w
    rfl
  right_inv τ := by
    apply Subtype.ext
    apply RelHom.ext
    intro w
    rfl

theorem emptyEdgeRevealEquiv_apply {u v : V} {ξ ζ : C} (c : C)
    (σ : EdgePinnedColoring G u v ξ ζ) (h : σ.val.colorClass c = ∅)
    (hξ : ξ ∈ eraseColorPalette c) (hζ : ζ ∈ eraseColorPalette c)
    (τ : {τ : EdgePinnedColoring G u v ξ ζ //
      revealEdgeOutside (eraseColorPalette c) τ = revealEdgeOutside (eraseColorPalette c) σ})
    (w : V) : ((emptyEdgeRevealEquiv c σ h hξ hζ τ).val w).val = τ.val.val w := by
  rw [emptyEdgeRevealEquiv]
  rfl

/-- All further reveals agree when the empty class is removed from the palette. -/
theorem emptyEdgeReveal_lifted_eq_iff {u v : V} {ξ ζ : C} (c : C)
    (σ : EdgePinnedColoring G u v ξ ζ) (h : σ.val.colorClass c = ∅)
    (hξ : ξ ∈ eraseColorPalette c) (hζ : ζ ∈ eraseColorPalette c) (T : Finset (eraseColorPalette c))
    (x y : {τ : EdgePinnedColoring G u v ξ ζ //
      revealEdgeOutside (eraseColorPalette c) τ = revealEdgeOutside (eraseColorPalette c) σ}) :
    revealEdgeOutside (liftedPalette T) x.val = revealEdgeOutside (liftedPalette T) y.val ↔
      revealEdgeOutside T (emptyEdgeRevealEquiv c σ h hξ hζ x) =
        revealEdgeOutside T (emptyEdgeRevealEquiv c σ h hξ hζ y) := by
  let e := emptyEdgeRevealEquiv c σ h hξ hζ
  have hmap (z : {τ : EdgePinnedColoring G u v ξ ζ //
      revealEdgeOutside (eraseColorPalette c) τ = revealEdgeOutside (eraseColorPalette c) σ})
      (w : V) : revealEdgeOutside (liftedPalette T) z.val w =
        Option.map Subtype.val (revealEdgeOutside T (e z) w) := by
    have hz : ((e z).val w).val = z.val.val w := emptyEdgeRevealEquiv_apply c σ h hξ hζ z w
    change (if z.val.val w ∈ liftedPalette T then none else some (z.val.val w)) =
      Option.map Subtype.val (if (e z).val w ∈ T then none else some ((e z).val w))
    rw [← hz]
    simp only [mem_liftedPalette_iff]
    split_ifs <;> rfl
  constructor
  · intro he
    funext w
    have he' := congrFun he w
    rw [hmap, hmap] at he'
    exact Option.map_injective Subtype.val_injective he'
  · intro he
    funext w
    rw [hmap, hmap, congrFun he w]

end

end Papers.arxiv_2607_10119
