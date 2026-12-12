module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.OuterplanarEarColoring
public import Papers.arxiv_2607_10119.PaletteReveal
public import Papers.arxiv_2607_10119.Entropy
public import Cslib.Probability.PMF
import Papers.arxiv_2607_10119.EntropyPushforward

import Papers.arxiv_2607_10119.Tensorization

/-!
# Revealing colors across an outerplanar ear

The endpoint colors determine the law in an ear. Relabeling the two hidden
colors preserves the revealed interior of the ear.
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)

variable {V C : Type*} {G : SimpleGraph V}

namespace OuterplanarCycleEar

variable (e : OuterplanarCycleEar G)

private def relabelPinned {W : Type*} {H : SimpleGraph W} {u v : W} {a b c d : C}
    (p : Equiv.Perm C) (ha : p a = c) (hb : p b = d) :
    EdgePinnedColoring H u v a b ≃ EdgePinnedColoring H u v c d :=
  (H.recolorOfEquiv p).subtypeEquiv fun σ ↦ by
    change (σ u = a ∧ σ v = b) ↔ (p (σ u) = c ∧ p (σ v) = d)
    rw [← ha, ← hb, p.injective.eq_iff, p.injective.eq_iff]

private noncomputable def relabelFiber (τ υ : (G.induce e.retained).Coloring C)
    (p : Equiv.Perm C) (ha : p (τ e.retainedLeft) = υ e.retainedLeft)
    (hb : p (τ e.retainedRight) = υ e.retainedRight) :
    {σ : G.Coloring C // e.restrictColoring σ = τ} ≃
    {σ : G.Coloring C // e.restrictColoring σ = υ} :=
  (e.coloringFiberEquiv τ).trans ((relabelPinned p ha hb).trans (e.coloringFiberEquiv υ).symm)

private theorem relabelFiber_apply (τ υ : (G.induce e.retained).Coloring C)
    (p : Equiv.Perm C) (ha : p (τ e.retainedLeft) = υ e.retainedLeft)
    (hb : p (τ e.retainedRight) = υ e.retainedRight)
    (σ : {σ : G.Coloring C // e.restrictColoring σ = τ}) {v : V} (hv : v ∈ e.interior) :
    (e.relabelFiber τ υ p ha hb σ).val v = p (σ.val v) := by
  obtain ⟨i, -, -, rfl⟩ := hv
  rw [← e.coloringFiberEquiv_apply υ (e.relabelFiber τ υ p ha hb σ) i]
  unfold relabelFiber
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  change p ((e.coloringFiberEquiv τ σ).val i) = p (σ.val (e.embed i))
  rw [e.coloringFiberEquiv_apply]

variable [DecidableEq C]

/-- Reveal the colors outside a palette at the interior vertices of the ear. -/
@[expose] def revealInterior (S : Finset C) (σ : G.Coloring C) (v : e.interior) : Option C :=
  paletteView S (σ v.val)

theorem reveal_partition (S : Finset C) (σ τ : G.Coloring C) :
    (revealOutside S (e.restrictColoring σ), e.revealInterior S σ) =
      (revealOutside S (e.restrictColoring τ), e.revealInterior S τ) ↔
      revealOutside S σ = revealOutside S τ := by
  classical
  constructor
  · intro h
    funext v
    by_cases hv : v ∈ e.interior
    · exact congrFun (congrArg Prod.snd h) ⟨v, hv⟩
    · have hp := congrFun (congrArg Prod.fst h) (⟨v, hv⟩ : e.retained)
      simpa only [revealOutside, e.restrictColoring_apply] using hp
  · intro h
    apply Prod.ext
    · funext v
      simpa only [revealOutside, e.restrictColoring_apply] using congrFun h v.val
    · funext v
      exact congrFun h v.val

variable [Fintype V] [Fintype C] [Nonempty (G.Coloring C)]

omit [DecidableEq C] in
open Classical in
/-- The uniform coloring law on the original graph has a uniform marginal
on the retained graph. -/
theorem uniform_map_restrict :
    let := Nonempty.map (e.restrictColoring (C := C)) inferInstance
    (uniformOfFintype (G.Coloring C)).map e.restrictColoring =
      uniformOfFintype ((G.induce e.retained).Coloring C) := by
  classical
  let := Nonempty.map (e.restrictColoring (C := C)) inferInstance
  let τ : (G.induce e.retained).Coloring C := Classical.choice inferInstance
  refine uniformOfFintype_map_of_fiberCard_const e.restrictColoring
    (Nat.card {σ : G.Coloring C // e.restrictColoring σ = τ}) fun υ ↦ ?_
  obtain ⟨p, ha, hb, -⟩ := exists_paletteView_perm_pair (Finset.univ : Finset C)
    (υ.valid e.retained_boundary_adj) (τ.valid e.retained_boundary_adj)
    (by simp [paletteView]) (by simp [paletteView])
  exact Nat.card_congr (e.relabelFiber υ τ p ha hb)

/-- Two equal retained reveals give equal conditional probabilities of each
interior reveal, as in equation (40). -/
theorem conditional_revealInterior_mass_eq (S : Finset C) (x y : G.Coloring C)
    (d : e.interior → Option C)
    (h : revealOutside S (e.restrictColoring x) = revealOutside S (e.restrictColoring y)) :
    let μ := uniformOfFintype (G.Coloring C)
    let r := e.restrictColoring (C := C)
    let o := e.revealInterior S
    fiberMass μ (fun z ↦ (r z, o z)) (r x, d) / fiberMass μ r (r x) =
      fiberMass μ (fun z ↦ (r z, o z)) (r y, d) / fiberMass μ r (r y) := by
  classical
  dsimp only
  let μ := uniformOfFintype (G.Coloring C)
  let r := e.restrictColoring (C := C)
  let o := e.revealInterior S
  let τ := r x
  let υ := r y
  have hx := fiberMass_pos μ r (uniform_toReal_pos x)
  have hy := fiberMass_pos μ r (uniform_toReal_pos y)
  let : Nonempty {z // r z = τ} := ⟨⟨x, rfl⟩⟩
  let : Nonempty {z // r z = υ} := ⟨⟨y, rfl⟩⟩
  obtain ⟨p, ha, hb, hp⟩ := exists_paletteView_perm_pair S
    (τ.valid e.retained_boundary_adj) (υ.valid e.retained_boundary_adj)
    (congrFun h e.retainedLeft) (congrFun h e.retainedRight)
  let t := e.relabelFiber τ υ p ha hb
  have hobs : (fun z : {z // r z = υ} ↦ o z.val) ∘ t = fun z ↦ o z.val := by
    funext z v
    change paletteView S ((t z).val v.val) = paletteView S (z.val v.val)
    rw [e.relabelFiber_apply τ υ p ha hb z v.property]
    exact paletteView_perm S p hp _
  rw [← fiberMass_conditionalPMF_eq μ r τ hx o d, ← fiberMass_conditionalPMF_eq μ r υ hy o d,
    conditional_uniform r x hx, conditional_uniform r y hy,
    ← pmf_map_toReal_eq_fiberMass, ← pmf_map_toReal_eq_fiberMass,
    ← uniformOfFintype_map_equiv t, PMF.map_comp, hobs]

end OuterplanarCycleEar

end

end Papers.arxiv_2607_10119
