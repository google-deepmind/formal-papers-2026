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

public import Papers.sandpile_density.PortClusterCycles
public import Papers.sandpile_density.PortClusterMeans
public import Papers.sandpile_density.PortClusterIncidence
public import Papers.sandpile_density.PortClusterSquares

/-!
# Deleting one bond per open square

The first coordinate of the lower endpoint orders the crossings of any fixed
cut, with the distinguished axis `i` playing the role of the first coordinate.
If a lowest crossing is deleted, the other three sides of its square contain a
crossing. The two sides parallel to `i` survive, and the remaining side would
cross strictly lower.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open Sandpile.Density

variable {d : ℕ}

open scoped Classical in
/-- A bond crosses the cut if its endpoints lie on opposite sides. -/
private def crossesCut (S : Finset (Site d)) (e : Bond d) : Prop :=
  ¬ (bondLo e ∈ S ↔ bondHi e ∈ S)

open scoped Classical in
/-- The edge opposite the starting site in direction `i`. The pair `q = (x,j)`
records the starting site and the transverse direction. -/
private def upperEdge (i : Fin d) (q : Bond d) : Bond d := (q.1 + unitVec i, q.2)

open scoped Classical in
private lemma upperEdge_injective (i : Fin d) : Function.Injective (upperEdge i) := by
  rintro ⟨x, j⟩ ⟨y, k⟩ h
  simp only [upperEdge, Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext h.1 h.2

open scoped Classical in
private def supportedSquare (i : Fin d) (B : Finset (Bond d)) (q : Bond d) : Prop :=
  q.2 ≠ i ∧ (q.1, i) ∈ B ∧ q ∈ B ∧ upperEdge i q ∈ B ∧ (q.1 + unitVec q.2, i) ∈ B

open scoped Classical in
/-- Deleting all the chosen upper edges preserves every nonempty cut. -/
private lemma surviving_crossing (i : Fin d) (B C : Finset (Bond d))
    (hC : ∀ q ∈ C, supportedSquare i B q) (S : Finset (Site d))
    (h : ∃ e ∈ B, crossesCut S e) :
    ∃ e ∈ B \ C.image (upperEdge i), crossesCut S e := by
  have hne : (B.filter (crossesCut S)).Nonempty := by
    obtain ⟨e, he, hc⟩ := h
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hc⟩⟩
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image _ (fun b : Bond d => b.1 i) hne
  obtain ⟨heb, hec⟩ := Finset.mem_filter.mp he
  by_cases hm : e ∈ C.image (upperEdge i)
  · obtain ⟨⟨x, j⟩, hq, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨_, hl, hb, _, hr⟩ := hC _ hq
    have stays (u : Site d) : (u, i) ∉ C.image (upperEdge i) := by
      intro hu
      obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hu
      exact (hC a ha).1 (congrArg Prod.snd heq)
    by_cases hleft : crossesCut S (x, i)
    · exact ⟨_, Finset.mem_sdiff.mpr ⟨hl, stays x⟩, hleft⟩
    by_cases hright : crossesCut S (x + unitVec j, i)
    · exact ⟨_, Finset.mem_sdiff.mpr ⟨hr, stays _⟩, hright⟩
    have hbottom : crossesCut S (x, j) := by
      intro hsame
      apply hec
      change x + unitVec i ∈ S ↔ x + unitVec i + unitVec j ∈ S
      rw [add_right_comm x]
      exact (not_not.mp hleft).symm.trans (hsame.trans (not_not.mp hright))
    have hle := hmin (x, j) (Finset.mem_filter.mpr ⟨hb, hbottom⟩)
    simp [upperEdge] at hle
  · exact ⟨e, Finset.mem_sdiff.mpr ⟨heb, hm⟩, hec⟩

open scoped Classical in
private lemma cycle_count (i : Fin d) (F : Finset (Site d)) (B C : Finset (Bond d))
    (hC : ∀ q ∈ C, supportedSquare i B q)
    (hcut : ∀ S ⊆ F, S.Nonempty → ∃ e ∈ B, crossesCut S e) :
    F.card + C.card ≤ B.card := by
  let D := C.image (upperEdge i)
  have hDB : D ⊆ B := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
    exact (hC q hq).2.2.2.1
  have hcard : D.card = C.card := Finset.card_image_of_injective _ (upperEdge_injective i)
  have hf : F.card ≤ ((B \ D).image shellBond).card := by
    apply card_le_of_cut
    intro S hS hne
    obtain ⟨e, he, hc⟩ := surviving_crossing i B C hC S (hcut S hS hne)
    refine ⟨shellBond e, Finset.mem_image_of_mem shellBond he, ?_⟩
    by_cases hl : bondLo e ∈ S
    · have hh : bondHi e ∉ S := fun h => hc (iff_of_true hl h)
      exact ⟨_, hl, _, hh, rfl⟩
    · have hh : bondHi e ∈ S := by
        by_contra hn
        exact hc (iff_of_false hl hn)
      exact ⟨_, hh, _, hl, Sym2.eq_swap⟩
  have hf' : F.card ≤ (B \ D).card := hf.trans Finset.card_image_le
  have hsum := Finset.card_sdiff_add_card_eq_card hDB
  omega

open scoped Classical in
/-- The finite set of vertices in the larger box belonging to infinite clusters. -/
private noncomputable def wetSites (W : Finset (Site d)) (ω : Shell.Bond d → Bool) :=
  W.filter (fun x => ω ∈ Shell.infiniteReach Shell.opens Set.univ x)

open scoped Classical in
/-- All open bonds with both endpoints in the chosen set of vertices. -/
private noncomputable def wetEdges (V : Finset (Site d)) (ω : Shell.Bond d → Bool) :=
  (V ×ˢ (Finset.univ : Finset (Fin d))).filter
    (fun e => bondHi e ∈ V ∧ ω (shellBond e) = true)

open scoped Classical in
private lemma mem_wetEdges {V : Finset (Site d)} {ω : Shell.Bond d → Bool} {e : Bond d} :
    e ∈ wetEdges V ω ↔ bondLo e ∈ V ∧ bondHi e ∈ V ∧ ω (shellBond e) = true := by
  simp [wetEdges, bondLo]

open scoped Classical in
private lemma wetPropagation {ω : Shell.Bond d → Bool} {x y : Site d} {e : Shell.Bond d}
    (hx : ω ∈ Shell.infiniteReach Shell.opens Set.univ x)
    (he : e.val = s(x, y)) (ho : ω e = true) :
    ω ∈ Shell.infiniteReach Shell.opens Set.univ y := by
  have link : Shell.linked Shell.opens ω Set.univ y x :=
    ⟨Set.mem_univ _, e, he.trans Sym2.eq_swap, ho⟩
  apply Set.Infinite.mono _ hx
  intro z hz
  exact Relation.ReflTransGen.head link hz

open scoped Classical in
/-- An open bond leaving a nonempty cut in the smaller box has its other
endpoint inside the larger box, in the same infinite cluster. -/
private lemma wetEdges_cut (W U : Finset (Site d)) (ω : Shell.Bond d → Bool)
    (hWU : W ⊆ U) (hstep : ∀ x ∈ W, ∀ s : Step d, stepSite x s ∈ U)
    (S : Finset (Site d)) (hS : S ⊆ wetSites W ω) (hne : S.Nonempty) :
    ∃ e ∈ wetEdges (wetSites U ω) ω, crossesCut S e := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨e, ho, u, hu, v, hv, he⟩ :=
    open_cut_of_infiniteReach hx (Finset.mem_filter.mp (hS hx)).2
  obtain ⟨huW, huInf⟩ := Finset.mem_filter.mp (hS hu)
  obtain ⟨t, rfl, _⟩ :=
    (readShell_adj ω u v).mpr ⟨Set.mem_univ _, e, he, ho⟩
  have hu' : u ∈ wetSites U ω := Finset.mem_filter.mpr ⟨hWU huW, huInf⟩
  have hv' : stepSite u t ∈ wetSites U ω :=
    Finset.mem_filter.mpr ⟨hstep u huW t, wetPropagation huInf he ho⟩
  have hop : ω (shellBond (stepBond u t)) = true := by
    rw [show shellBond (stepBond u t) = e from
      Subtype.ext ((shellBond_step u t).trans he.symm)]
    exact ho
  refine ⟨stepBond u t, ?_⟩
  rw [mem_wetEdges, crossesCut]
  rcases stepBond_endpoints u t with ⟨hl, hh⟩ | ⟨hl, hh⟩
  · rw [hl, hh]
    exact ⟨⟨hu', hv', hop⟩, fun h => hv (h.mp hu)⟩
  · rw [hl, hh]
    exact ⟨⟨hv', hu', hop⟩, fun h => hv (h.mpr hu)⟩

open scoped Classical in
private lemma wetEdges_incidence (U : Finset (Site d)) (ω : Shell.Bond d → Bool) :
    2 * (wetEdges (wetSites U ω) ω).card ≤
      ∑ y ∈ U, if ω ∈ Shell.infiniteReach Shell.opens Set.univ y
        then {e : Shell.Bond d | y ∈ e.val ∧ ω e = true}.ncard else 0 := by
  let B := wetEdges (wetSites U ω) ω
  have hinj : Function.Injective (shellBond (d := d)) := (shellBondEquiv d).injective
  change 2 * B.card ≤ _
  rw [← Finset.card_image_of_injective B hinj]
  apply cycleIncidence_bound
  intro e he
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hl, hh, ho⟩ := mem_wetEdges.mp hb
  refine ⟨ho, ?_⟩
  intro y hy
  change y ∈ s(bondLo b, bondHi b) at hy
  rcases Sym2.mem_iff.mp hy with rfl | rfl
  · exact Finset.mem_filter.mp hl
  · exact Finset.mem_filter.mp hh

open scoped Classical in
/-- Each qualifying square in the smaller box contributes all four of its
open edges to the graph in the larger box. -/
private lemma wetEdges_square (i : Fin d) (W U : Finset (Site d))
    (ω : Shell.Bond d → Bool) (hWU : W ⊆ U)
    (hstep : ∀ x ∈ W, ∀ s : Step d, stepSite x s ∈ U)
    (hcorner : ∀ x ∈ W, ∀ j, j ≠ i → x + unitVec i + unitVec j ∈ U)
    (q : Bond d) (hq : q ∈ ((W ×ˢ (Finset.univ.erase i)).filter
      (fun a => ω ∈ cycleSquare a.1 i a.2))) :
    supportedSquare i (wetEdges (wetSites U ω) ω) q := by
  obtain ⟨x, j⟩ := q
  obtain ⟨hpos, hopen⟩ := Finset.mem_filter.mp hq
  obtain ⟨hx, hj⟩ := Finset.mem_product.mp hpos
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  change ω ∈ cycleSquare x i j at hopen
  have hx' : x ∈ wetSites U ω :=
    Finset.mem_filter.mpr ⟨hWU hx, cycleSquare_percolating hopen (by simp)⟩
  have hxi : x + unitVec i ∈ wetSites U ω :=
    Finset.mem_filter.mpr ⟨hstep x hx (i, true), cycleSquare_percolating hopen (by simp)⟩
  have hxj : x + unitVec j ∈ wetSites U ω :=
    Finset.mem_filter.mpr ⟨hstep x hx (j, true), cycleSquare_percolating hopen (by simp)⟩
  have hxij : x + unitVec i + unitVec j ∈ wetSites U ω :=
    Finset.mem_filter.mpr ⟨hcorner x hx j hji, cycleSquare_percolating hopen (by simp)⟩
  have hxji : x + unitVec j + unitVec i ∈ wetSites U ω := by
    rwa [add_right_comm x]
  obtain ⟨ho₁, ho₂, ho₃, ho₄, _⟩ := hopen
  exact ⟨hji, mem_wetEdges.mpr ⟨hx', hxi, ho₁⟩, mem_wetEdges.mpr ⟨hx', hxj, ho₂⟩,
    mem_wetEdges.mpr ⟨hxi, hxij, ho₃⟩, mem_wetEdges.mpr ⟨hxj, hxji, ho₄⟩⟩

open scoped Classical in
/-- Twice the count of percolating vertices and open percolating squares
in `W` is bounded by the total open degree of percolating vertices in `U`.
The argument works for arbitrary finite sets satisfying the three containment
conditions. The squares may share sites and bonds. -/
theorem cycleDeletion_bound (i : Fin d) (W U : Finset (Site d)) (ω : Shell.Bond d → Bool)
    (hWU : W ⊆ U) (hstep : ∀ x ∈ W, ∀ s : Step d, stepSite x s ∈ U)
    (hcorner : ∀ x ∈ W, ∀ j, j ≠ i → x + unitVec i + unitVec j ∈ U) :
    2 * ((W.filter (fun x => ω ∈ Shell.infiniteReach Shell.opens Set.univ x)).card +
      ((W ×ˢ (Finset.univ.erase i)).filter (fun a => ω ∈ cycleSquare a.1 i a.2)).card) ≤
      ∑ y ∈ U, if ω ∈ Shell.infiniteReach Shell.opens Set.univ y
        then {e : Shell.Bond d | y ∈ e.val ∧ ω e = true}.ncard else 0 := by
  refine le_trans (Nat.mul_le_mul_left 2 ?_) (wetEdges_incidence U ω)
  exact cycle_count i (wetSites W ω) _ _
    (wetEdges_square i W U ω hWU hstep hcorner) (wetEdges_cut W U ω hWU hstep)

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
