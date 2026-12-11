module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.ChordalRevealEntropy
public import Papers.arxiv_2607_10119.ColoringAttachment
public import Papers.arxiv_2607_10119.PaletteReveal
import Papers.arxiv_2607_10119.EntropyPushforward
import Mathlib.Tactic

/-!
# An isolated or pendant vertex in the outerplanar induction
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph Cslib.Probability.PMF
open scoped BigOperators ENNReal

variable {V C : Type*} {G : SimpleGraph V}

private theorem mem_available_of_no_neighbor (v : V) (hn : ¬ ∃ w, G.Adj v w)
    (τ : (G.induce (retainedVertices v)).Coloring C) (c : C) : c ∈ AvailableColors v τ := by
  intro hc
  obtain ⟨u, hu, _⟩ := mem_usedNeighborColors_iff.mp hc
  exact hn ⟨u.val, hu⟩

private theorem mem_available_iff_ne_unique_neighbor {v w : V} (hw : G.Adj v w)
    (hNbr : (G.neighborSet v).Subsingleton)
    (τ : (G.induce (retainedVertices v)).Coloring C) (c : C) :
    c ∈ AvailableColors v τ ↔ c ≠ τ ⟨w, G.ne_of_adj hw.symm⟩ := by
  constructor
  · intro hc hce
    exact hc (mem_usedNeighborColors_iff.mpr ⟨_, hw, hce.symm⟩)
  · intro hne hc
    obtain ⟨u, hu, hc⟩ := mem_usedNeighborColors_iff.mp hc
    have he : u = (⟨w, G.ne_of_adj hw.symm⟩ : retainedVertices v) :=
      Subtype.ext (hNbr hu hw)
    rw [he] at hc
    exact hne hc.symm

private theorem exists_availableColors_equiv_of_reveal_eq [DecidableEq C] (v : V)
    (hNbr : (G.neighborSet v).Subsingleton) (S : Finset C)
    (τ η : (G.induce (retainedVertices v)).Coloring C)
    (h : revealOutside S τ = revealOutside S η) :
    ∃ e : AvailableColors v τ ≃ AvailableColors v η,
      ∀ c, paletteView S (e c).val = paletteView S c.val := by
  by_cases hn : ∃ w, G.Adj v w
  · obtain ⟨w, hw⟩ := hn
    let u : retainedVertices v := ⟨w, G.ne_of_adj hw.symm⟩
    have hview : paletteView S (τ u) = paletteView S (η u) := congrFun h u
    let p := Equiv.swap (τ u) (η u)
    have hp : p (τ u) = η u := Equiv.swap_apply_left _ _
    have ha (c : C) : c ∈ AvailableColors v τ ↔ p c ∈ AvailableColors v η := by
      rw [mem_available_iff_ne_unique_neighbor hw hNbr,
        mem_available_iff_ne_unique_neighbor hw hNbr]
      change c ≠ τ u ↔ p c ≠ η u
      rw [← hp, p.injective.ne_iff]
    refine ⟨p.subtypeEquiv ha, ?_⟩
    intro c
    exact paletteView_perm S p (swap_of_same_paletteView S hview) c.val
  · refine ⟨Equiv.subtypeEquivRight (fun c ↦ ?_), fun _ ↦ rfl⟩
    exact ⟨fun _ ↦ mem_available_of_no_neighbor v hn η c,
      fun _ ↦ mem_available_of_no_neighbor v hn τ c⟩

private abbrev vertexStar (G : SimpleGraph V) (v : V) : Set V :=
  {w | w = v ∨ G.Adj v w}

private def vertexStarCenter (G : SimpleGraph V) (v : V) : vertexStar G v :=
  ⟨v, Or.inl rfl⟩

private theorem vertexStar_complete (v : V) (hNbr : (G.neighborSet v).Subsingleton) :
    G.induce (vertexStar G v) = ⊤ := by
  ext x y
  constructor
  · exact (G.induce (vertexStar G v)).ne_of_adj
  · intro h
    have hne : x.val ≠ y.val := fun he ↦ h (Subtype.ext he)
    rcases x.property with hx | hx <;> rcases y.property with hy | hy
    · exact (hne (hx.trans hy.symm)).elim
    · change G.Adj x.val y.val
      rwa [hx]
    · change G.Adj x.val y.val
      rw [hy]
      exact hx.symm
    · exact (hne (hNbr hx hy)).elim

private def vertexStarRestriction (v : V) (u : retainedVertices (vertexStarCenter G v)) :
    retainedVertices v :=
  ⟨u.val.val, fun h ↦ u.property (Subtype.ext h)⟩

private def vertexStarPin (v : V) (τ : (G.induce (retainedVertices v)).Coloring C) :
    ((G.induce (vertexStar G v)).induce (retainedVertices (vertexStarCenter G v))).Coloring C :=
  Coloring.mk (fun u ↦ τ (vertexStarRestriction v u)) (fun ha ↦ τ.valid ha)

private abbrev VertexStarPinned (v : V) (τ : (G.induce (retainedVertices v)).Coloring C) :=
  PinnedColoring (retainedVertices (vertexStarCenter G v)) (vertexStarPin v τ)

private def restrictVertexFiberToStar (v : V) (τ : (G.induce (retainedVertices v)).Coloring C)
    (σ : {σ // deleteVertexColoring v σ = τ}) : VertexStarPinned v τ :=
  ⟨Coloring.mk (fun x ↦ σ.val x.val) (fun h ↦ σ.val.valid h), fun u ↦ by
    change σ.val u.val.val = τ (vertexStarRestriction v u)
    have he := congrArg (fun η ↦ η (vertexStarRestriction v u)) σ.property
    rw [deleteVertexColoring_apply] at he
    exact he⟩

private theorem restrictVertexFiberToStar_apply (v : V)
    (τ : (G.induce (retainedVertices v)).Coloring C) (σ : {σ // deleteVertexColoring v σ = τ})
    (u : vertexStar G v) : (restrictVertexFiberToStar v τ σ).val u = σ.val u.val := by
  unfold restrictVertexFiberToStar
  rfl

private noncomputable def vertexFiberStarEquiv (v : V)
    (τ : (G.induce (retainedVertices v)).Coloring C) :
    {σ // deleteVertexColoring v σ = τ} ≃ VertexStarPinned v τ := by
  classical
  refine Equiv.ofBijective (restrictVertexFiberToStar v τ) ⟨?_, ?_⟩
  · intro σ η he
    apply (deleteVertexColoringFiberEquiv v τ).injective
    apply Subtype.ext
    simp only [deleteVertexColoringFiberEquiv_apply]
    have h := congrArg (fun x : VertexStarPinned v τ ↦ x.val (vertexStarCenter G v)) he
    simpa only [restrictVertexFiberToStar_apply, vertexStarCenter] using h
  · intro ρ
    let c := ρ.val (vertexStarCenter G v)
    have hc : c ∈ AvailableColors v τ := by
      intro h
      obtain ⟨u, hu, hc⟩ := mem_usedNeighborColors_iff.mp h
      let w : vertexStar G v := ⟨u.val, Or.inr hu⟩
      have hne : w ≠ vertexStarCenter G v := fun he ↦ u.property (congrArg Subtype.val he)
      have hpin : ρ.val w = τ u := ρ.property ⟨w, hne⟩
      exact ρ.val.valid (v := w) (w := vertexStarCenter G v) hu.symm (hpin.trans hc)
    let a : AvailableColors v τ := ⟨c, hc⟩
    let σ := (deleteVertexColoringFiberEquiv v τ).symm a
    refine ⟨σ, Subtype.ext ?_⟩
    apply RelHom.ext
    intro w
    by_cases hw : w = vertexStarCenter G v
    · subst w
      rw [restrictVertexFiberToStar_apply]
      exact (deleteVertexColoringFiberEquiv_apply v τ σ).symm.trans
        (congrArg Subtype.val ((deleteVertexColoringFiberEquiv v τ).apply_symm_apply a))
    · have hρ := ρ.property ⟨w, hw⟩
      have hσ := (restrictVertexFiberToStar v τ σ).property ⟨w, hw⟩
      exact hσ.trans hρ.symm

private theorem vertexFiberStarEquiv_apply (v : V) (τ : (G.induce (retainedVertices v)).Coloring C)
    (σ : {σ // deleteVertexColoring v σ = τ}) (u : vertexStar G v) :
    (vertexFiberStarEquiv v τ σ).val u = σ.val u.val := by
  change (restrictVertexFiberToStar v τ σ).val u = _
  exact restrictVertexFiberToStar_apply v τ σ u

variable [Fintype V] [Fintype C] [DecidableEq C] [Nonempty (G.Coloring C)]

open Classical in
private theorem vertexMask_fiberMass_ratio_eq (v : V) (hNbr : (G.neighborSet v).Subsingleton)
    (S : Finset C) (x y : G.Coloring C) (d : Option C)
    (h : revealOutside S (deleteVertexColoring v x) = revealOutside S (deleteVertexColoring v y)) :
    let μ := uniformOfFintype (G.Coloring C)
    let r := deleteVertexColoring (G := G) (C := C) v
    let obs (σ : G.Coloring C) := paletteView S (σ v)
    fiberMass μ (fun σ ↦ (r σ, obs σ)) (r x, d) / fiberMass μ r (r x) =
      fiberMass μ (fun σ ↦ (r σ, obs σ)) (r y, d) / fiberMass μ r (r y) := by
  classical
  let μ := uniformOfFintype (G.Coloring C)
  let r := deleteVertexColoring (G := G) (C := C) v
  let obs (σ : G.Coloring C) := paletteView S (σ v)
  let X := {σ // r σ = r x}
  let Y := {σ // r σ = r y}
  let : Nonempty X := ⟨⟨x, rfl⟩⟩
  let : Nonempty Y := ⟨⟨y, rfl⟩⟩
  let ex := deleteVertexColoringFiberEquiv v (r x)
  let ey := deleteVertexColoringFiberEquiv v (r y)
  obtain ⟨p, hp⟩ := exists_availableColors_equiv_of_reveal_eq v hNbr S (r x) (r y) h
  let e : X ≃ Y := ex.trans (p.trans ey.symm)
  have he (a : X) : obs (e a).val = obs a.val := by
    have hout : (e a).val v = (p (ex a)).val := by
      rw [← deleteVertexColoringFiberEquiv_apply v (r y) (e a)]
      change (ey (ey.symm (p (ex a)))).val = _
      rw [Equiv.apply_symm_apply]
    change paletteView S ((e a).val v) = paletteView S (a.val v)
    rw [hout, ← deleteVertexColoringFiberEquiv_apply v (r x) a]
    exact hp (ex a)
  have hx := fiberMass_pos μ r (uniform_toReal_pos x)
  have hy := fiberMass_pos μ r (uniform_toReal_pos y)
  change fiberMass μ (fun σ ↦ (r σ, obs σ)) (r x, d) / fiberMass μ r (r x) =
    fiberMass μ (fun σ ↦ (r σ, obs σ)) (r y, d) / fiberMass μ r (r y)
  rw [← fiberMass_conditionalPMF_eq μ r (r x) hx obs d,
    ← fiberMass_conditionalPMF_eq μ r (r y) hy obs d]
  rw [conditional_uniform r x hx, conditional_uniform r y hy]
  change fiberMass (uniformOfFintype X) (fun a ↦ obs a.val) d =
    fiberMass (uniformOfFintype Y) (fun a ↦ obs a.val) d
  rw [← pmf_map_toReal_eq_fiberMass, ← pmf_map_toReal_eq_fiberMass,
    ← uniformOfFintype_map_equiv e, PMF.map_comp]
  congr 2
  apply congrArg (fun g : X → Option C ↦ (uniformOfFintype X).map g)
  funext a
  exact (he a).symm

omit [Fintype V] [Nonempty (G.Coloring C)] in
open Classical in
private theorem entropy_uniform_vertexFiber_le [Finite V]
    (v : V) (hNbr : (G.neighborSet v).Subsingleton)
    (hq : 3 ≤ Fintype.card C) (x : G.Coloring C)
    (i : Fintype {σ // deleteVertexColoring v σ = deleteVertexColoring v x})
    (f : {σ // deleteVertexColoring v σ = deleteVertexColoring v x} → ℝ)
    (hf : ∀ z, 0 ≤ f z) :
    let X := {σ // deleteVertexColoring v σ = deleteVertexColoring v x}
    let _ : Nonempty X := ⟨⟨x, rfl⟩⟩
    let _ : Fintype X := i
    let μ := uniformOfFintype X
    entropy μ f ≤ ∑ S ∈ (Finset.univ : Finset C).powersetCard 2,
      expectedConditionalEntropy μ (fun σ ↦ paletteView S (σ.val v)) f := by
  classical
  let τ := deleteVertexColoring v x
  let X := {σ // deleteVertexColoring v σ = τ}
  let : Nonempty X := ⟨⟨x, rfl⟩⟩
  let : Fintype X := i
  let : Fintype (vertexStar G v) := Fintype.ofFinite _
  let P := VertexStarPinned v τ
  let e : X ≃ P := vertexFiberStarEquiv v τ
  let : Nonempty P := Nonempty.map e inferInstance
  let pinFintype : Fintype P := Fintype.ofEquiv X e
  let := pinFintype
  let μ := uniformOfFintype X
  let ν := uniformOfFintype P
  let g (z : P) := f (e.symm z)
  let H := G.induce (vertexStar G v)
  let K : Set (vertexStar G v) := retainedVertices (vertexStarCenter G v)
  have hH : H = ⊤ := vertexStar_complete v hNbr
  have hChordal : H.IsChordal := by rw [hH]; exact isChordal_top
  have hK : H.IsClique K := by
    rw [hH]
    intro _ _ _ _ hne
    exact hne
  have hq2 : 2 ≤ Fintype.card C := by omega
  have hacte := acte_pinned_chordal_with_fintype (V := vertexStar G v) (C := C) (G := H) (K := K)
    (κ := vertexStarPin v τ) hChordal hK hq2 pinFintype
  have hmap : μ.map e = ν := uniformOfFintype_map_equiv e
  have hent : entropy ν g = entropy μ f := by
    rw [← hmap, entropy_map_equiv]
    simp only [g, Equiv.symm_apply_apply]
  have hcenter (z : X) : (e z).val (vertexStarCenter G v) = z.val v :=
    vertexFiberStarEquiv_apply v τ z (vertexStarCenter G v)
  have hmask (S : Finset C) :
      expectedConditionalEntropy ν (fun (z : P) w ↦ paletteView S (z.val w)) g =
        expectedConditionalEntropy μ (fun z ↦ paletteView S (z.val v)) f := by
    rw [← hmap, expectedConditionalEntropy_map_equiv]
    simp only [g, Equiv.symm_apply_apply]
    apply expectedConditionalEntropy_congr_observe
    intro a b
    constructor
    · intro hab
      have hc := congrFun hab (vertexStarCenter G v)
      simpa only [hcenter] using hc
    · intro hab
      funext w
      by_cases hw : w = vertexStarCenter G v
      · subst w
        simpa only [hcenter] using hab
      · have ha := (e a).property ⟨w, hw⟩
        have hb := (e b).property ⟨w, hw⟩
        exact congrArg (paletteView S) (ha.trans hb.symm)
  have hbound := hacte.2 g (fun z ↦ hf (e.symm z))
  change entropy ν g ≤ 1 * ∑ S ∈ (Finset.univ : Finset C).powersetCard 2,
    expectedConditionalEntropy ν (fun (z : P) w ↦ paletteView S (z.val w)) g at hbound
  simpa only [hent, hmask, one_mul] using hbound

omit [Fintype V] [Fintype C] [Nonempty (G.Coloring C)] in
/-- The retained reveal and the mask at the deleted vertex encode the full reveal. -/
theorem vertexMask_partition_iff (v : V) (S : Finset C) (x y : G.Coloring C) :
    (revealOutside S (deleteVertexColoring v x), paletteView S (x v)) =
        (revealOutside S (deleteVertexColoring v y), paletteView S (y v)) ↔
      revealOutside S x = revealOutside S y := by
  classical
  constructor
  · intro h
    funext u
    by_cases hu : u = v
    · subst u
      exact congrArg Prod.snd h
    · have he := congrFun (congrArg Prod.fst h) ⟨u, hu⟩
      simpa only [revealOutside, deleteVertexColoring_apply] using he
  · intro h
    apply Prod.ext
    · funext u
      simpa only [revealOutside, deleteVertexColoring_apply] using congrFun h u.val
    · exact congrFun h v

open Classical in
/-- Case I of the outerplanar ACTE induction. Deleting an isolated or pendant vertex
preserves an ACTE bound with constant at least one. -/
theorem acte_deleteVertex_of_subsingleton_neighbors (v : V) (hNbr : (G.neighborSet v).Subsingleton)
    (hq : 3 ≤ Fintype.card C) {κ : ℝ} (hκ : 1 ≤ κ)
    (hBase : let _ : Nonempty ((G.induce (retainedVertices v)).Coloring C) :=
        Nonempty.map (deleteVertexColoring v) inferInstance
      ACTE (uniformOfFintype ((G.induce (retainedVertices v)).Coloring C)) (fun x u ↦ x u) κ) :
    ACTE (uniformOfFintype (G.Coloring C)) (fun x u ↦ x u) κ := by
  classical
  let r := deleteVertexColoring (G := G) (C := C) v
  let μ := uniformOfFintype (G.Coloring C)
  let : Nonempty ((G.induce (retainedVertices v)).Coloring C) := Nonempty.map r inferInstance
  let obs (i : WSKColorPair C) (σ : G.Coloring C) := paletteView i.val (σ v)
  have hvs : G.IsSimplicial v := IsClique.of_subsingleton hNbr
  have hMap := uniformOfFintype_map_deleteVertexColoring (C := C) v hvs
  apply acte_of_uniform_coloring_attachment r hMap obs hBase
    (fun i ↦ vertexMask_partition_iff v i.val) (fun i ↦ vertexMask_fiberMass_ratio_eq v hNbr i.val)
  dsimp only
  intro f hf x hp
  let F := {y // r y = r x}
  let : Nonempty F := ⟨⟨x, rfl⟩⟩
  let : DecidablePred (fun y ↦ r y = r x) := Classical.decPred _
  let ν : PMF F := conditionalPMF μ r (r x) hp
  let u := uniformOfFintype F
  have hu : ν = u := by
    have h := conditional_uniform r x hp
    refine h.trans ?_
    exact congrArg (fun ft : Fintype F ↦ @uniformOfFintype F ft inferInstance)
      (Subsingleton.elim _ _)
  let term (i : WSKColorPair C) :=
    expectedConditionalEntropy u (fun y ↦ obs i y.val) (fun y ↦ f y.val)
  have h : entropy u (fun y ↦ f y.val) ≤ ∑ i, term i := by
    change entropy u (fun y ↦ f y.val) ≤ ∑ i : WSKColorPair C,
      expectedConditionalEntropy u (fun y ↦ paletteView i.val (y.val v)) (fun y ↦ f y.val)
    rw [sum_wskColorPair (fun S ↦
      expectedConditionalEntropy u (fun y ↦ paletteView S (y.val v)) (fun y ↦ f y.val))]
    exact entropy_uniform_vertexFiber_le v hNbr hq x inferInstance _ (fun y ↦ hf y.val)
  have hsum : 0 ≤ ∑ i, term i :=
    (entropy_nonneg u (f := fun y ↦ f y.val) (fun y ↦ hf y.val)).trans h
  have hmul : entropy u (fun y ↦ f y.val) ≤ κ * ∑ i : WSKColorPair C,
      expectedConditionalEntropy u (fun y ↦ obs i y.val) (fun y ↦ f y.val) :=
    h.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hκ hsum)
  rw [← hu] at hmul
  exact hmul

end

end Papers.arxiv_2607_10119
