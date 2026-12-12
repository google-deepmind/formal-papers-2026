module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.ChordalPinning
public import Papers.arxiv_2607_10119.Pinning
import Mathlib.Tactic

/-!
# Reveals of a pinned coloring

After revealing color classes, the original pinned vertices that survive still
form a clique. The reveal fiber keeps those pins on the smaller induced graph.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal
open Cslib.Probability.PMF
open SimpleGraph

variable {V C : Type*} {G : SimpleGraph V}

/-- The original pins whose vertices have survived the reveal. -/
abbrev revealPinSet (K : Set V) (S : Finset C) (σ : G.Coloring C) :
    Set (unpinnedVertices S σ) := {u | u.val ∈ K}

/-- The original pin colors, in the palette that remains after the reveal. -/
def revealPinColoring (K : Set V) (S : Finset C) (σ : G.Coloring C) :
    ((G.induce (unpinnedVertices S σ)).induce (revealPinSet K S σ)).Coloring S :=
  SimpleGraph.Coloring.mk (fun u ↦ ⟨σ u.val.val, u.val.property⟩)
    (fun hadj heq ↦ σ.valid hadj (congrArg Subtype.val heq))

theorem revealPinColoring_apply (K : Set V) (S : Finset C) (σ : G.Coloring C)
    (u : revealPinSet K S σ) : (revealPinColoring K S σ u).val = σ u.val.val := by
  rw [revealPinColoring]
  rfl

theorem isClique_revealPinSet {K : Set V} (hK : G.IsClique K)
    (S : Finset C) (σ : G.Coloring C) :
    (G.induce (unpinnedVertices S σ)).IsClique (revealPinSet K S σ) :=
  fun _ hu _ hw hne ↦ hK hu hw (fun h ↦ hne (Subtype.ext h))

variable [DecidableEq C]

/-- The partial reveal as a statistic on an already pinned coloring space. -/
@[expose] def revealPinnedOutside {K : Set V} {κ : (G.induce K).Coloring C}
    (S : Finset C) (σ : PinnedColoring K κ) : V → Option C :=
  revealOutside S σ.val

private def swapPinRevealSubtypes {K : Set V} {κ : (G.induce K).Coloring C}
    (S : Finset C) (σ : PinnedColoring K κ) :
    {τ : PinnedColoring K κ // revealPinnedOutside S τ = revealPinnedOutside S σ} ≃
      {τ : {τ : G.Coloring C // revealOutside S τ = revealOutside S σ.val} //
        ∀ u : K, τ.val u.val = κ u} where
  toFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  invFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The revealed fiber is a proper coloring of the surviving induced graph
with the original pins retained where applicable. -/
def pinnedRevealEquiv {K : Set V} {κ : (G.induce K).Coloring C}
    (S : Finset C) (σ : PinnedColoring K κ) :
    {τ : PinnedColoring K κ // revealPinnedOutside S τ = revealPinnedOutside S σ} ≃
      PinnedColoring (revealPinSet K S σ.val) (revealPinColoring K S σ.val) :=
  (swapPinRevealSubtypes S σ).trans ((pinnedColoringEquiv S σ.val).subtypeEquiv (by
    intro x
    constructor
    · intro hx u
      apply Subtype.ext
      rw [pinnedColoringEquiv_apply, revealPinColoring_apply]
      let w : K := ⟨u.val.val, u.property⟩
      exact (hx w).trans (σ.property w).symm
    · intro hx w
      by_cases hw : σ.val w.val ∈ S
      · let u : revealPinSet K S σ.val := ⟨⟨w.val, hw⟩, w.property⟩
        have he := congrArg Subtype.val (hx u)
        rw [pinnedColoringEquiv_apply, revealPinColoring_apply] at he
        exact he.trans (σ.property w)
      · exact (eq_of_not_mem_palette_of_reveal_eq x.property hw).trans (σ.property w)))

theorem pinnedRevealEquiv_val {K : Set V} {κ : (G.induce K).Coloring C}
    (S : Finset C) (σ : PinnedColoring K κ)
    (τ : {τ : PinnedColoring K κ // revealPinnedOutside S τ = revealPinnedOutside S σ}) :
    (pinnedRevealEquiv S σ τ).val =
      pinnedColoringEquiv S σ.val ⟨τ.val.val, τ.property⟩ := by
  rw [pinnedRevealEquiv]
  rfl

theorem pinnedRevealEquiv_apply {K : Set V} {κ : (G.induce K).Coloring C}
    (S : Finset C) (σ : PinnedColoring K κ)
    (τ : {τ : PinnedColoring K κ // revealPinnedOutside S τ = revealPinnedOutside S σ})
    (u : unpinnedVertices S σ.val) :
    ((pinnedRevealEquiv S σ τ).val u).val = τ.val.val u.val := by
  rw [pinnedRevealEquiv_val, pinnedColoringEquiv_apply]

/-- Embed the palette of surviving colors into the original palette. -/
abbrev liftedPalette {S : Finset C} (T : Finset S) : Finset C :=
  T.map (Function.Embedding.subtype (fun c ↦ c ∈ S))

omit [DecidableEq C] in
theorem liftedPalette_subset {S : Finset C} (T : Finset S) : liftedPalette T ⊆ S :=
  fun _ h ↦ Finset.property_of_mem_map_subtype T h

omit [DecidableEq C] in
theorem mem_liftedPalette_iff {S : Finset C} (T : Finset S) (a : S) :
    a.val ∈ liftedPalette T ↔ a ∈ T := by
  simp only [liftedPalette, Finset.mem_map, Function.Embedding.subtype_apply]
  exact ⟨fun ⟨b, hb, h⟩ ↦ (Subtype.ext h : b = a) ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩

omit [DecidableEq C] in
theorem liftedPalette_powersetCard (S : Finset C) (k : ℕ) :
    ((Finset.univ : Finset S).powersetCard k).map
      (Finset.mapEmbedding (Function.Embedding.subtype (fun c ↦ c ∈ S))).toEmbedding =
      S.powersetCard k := by
  rw [← Finset.powersetCard_map, Finset.univ_eq_attach, Finset.attach_map_val]

/-- The subsequent single-color reveal inside the fiber is the corresponding
color class of the smaller pinned coloring. -/
theorem pinnedReveal_erase_eq_iff {K : Set V} {κ : (G.induce K).Coloring C}
    (S : Finset C) (σ : PinnedColoring K κ) (c : S)
    (x y : {τ : PinnedColoring K κ // revealPinnedOutside S τ = revealPinnedOutside S σ}) :
    revealPinnedOutside (S.erase c.val) x.val = revealPinnedOutside (S.erase c.val) y.val ↔
      (pinnedRevealEquiv S σ x).val.colorClass c =
        (pinnedRevealEquiv S σ y).val.colorClass c := by
  rw [pinnedRevealEquiv_val, pinnedRevealEquiv_val]
  exact revealOutside_erase_eq_iff S σ.val c ⟨x.val.val, x.property⟩ ⟨y.val.val, y.property⟩

/-- Arbitrary subsequent reveals also agree with the surviving color palette. -/
theorem pinnedReveal_lifted_eq_iff {K : Set V} {κ : (G.induce K).Coloring C}
    (S : Finset C) (σ : PinnedColoring K κ) (T : Finset S)
    (x y : {τ : PinnedColoring K κ // revealPinnedOutside S τ = revealPinnedOutside S σ}) :
    revealPinnedOutside (liftedPalette T) x.val = revealPinnedOutside (liftedPalette T) y.val ↔
      revealPinnedOutside T (pinnedRevealEquiv S σ x) =
        revealPinnedOutside T (pinnedRevealEquiv S σ y) := by
  have hLocal (z : {τ : PinnedColoring K κ // revealPinnedOutside S τ = revealPinnedOutside S σ})
      (w : unpinnedVertices S σ.val) :
      revealPinnedOutside (liftedPalette T) z.val w.val =
        Option.map Subtype.val (revealPinnedOutside T (pinnedRevealEquiv S σ z) w) := by
    let q := (pinnedRevealEquiv S σ z).val w
    have he : q.val = z.val.val w.val := pinnedRevealEquiv_apply S σ z w
    change (if z.val.val w.val ∈ liftedPalette T then none else some (z.val.val w.val)) =
      Option.map Subtype.val (if q ∈ T then none else some q)
    rw [← he]
    simp only [mem_liftedPalette_iff]
    split_ifs <;> rfl
  constructor
  · intro h
    funext w
    have hval := congrFun h w.val
    rw [hLocal x w, hLocal y w] at hval
    exact Option.map_injective Subtype.val_injective hval
  · intro h
    funext w
    by_cases hw : σ.val w ∈ S
    · let u : unpinnedVertices S σ.val := ⟨w, hw⟩
      exact (hLocal x u).trans ((congrArg (Option.map Subtype.val) (congrFun h u)).trans
        (hLocal y u).symm)
    · have hx : x.val.val w = σ.val w := eq_of_not_mem_palette_of_reveal_eq x.property hw
      have hy : y.val.val w = σ.val w := eq_of_not_mem_palette_of_reveal_eq y.property hw
      simp only [revealPinnedOutside, revealOutside, hx, hy]

end

end Papers.arxiv_2607_10119
