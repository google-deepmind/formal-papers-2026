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

public import Papers.sandpile_density.PortShellGraph

/-!
# Local data from a legal run

The last toppling at a site fixes the grains subsequently received from
neighbours. At an interior site the full neighbour list also gives the
exact balance equation. No condition on the exterior heights is needed.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell


variable {d : ℕ} {V : Type*} [DecidableEq V]

open scoped Classical in
/-- Pull the firing counts and last firing times onto the observed sites.
The embedding need only cover the observed region. -/
theorem run_data {ω : Bond d → Bool} {U Z : Finset (Vertex d)}
    {G : Sandpile.Tip.Graph V} {o : V} {n t : ℕ} {h f : V → ℕ} {H : Vertex d → ℕ}
    (loc : V → Vertex d) (hinj : Function.Injective loc)
    (hnodup : ∀ x, (G.adj x).Nodup)
    (hr : Sandpile.Tip.Run G (fun x => if x = o then n else 0) h f t)
    (hst : Sandpile.Tip.Stable G h)
    (hgraph : ∀ x y, y ∈ G.adj x ↔ bondAdj ω (loc x) (loc y))
    (hU : ∀ z ∈ U, ∃ x, loc x = z ∧ H z = h x)
    (ho : loc o ∉ U)
    (hz : ∀ z, z ∈ Z ↔ z ∈ U ∧ ∀ x, loc x = z → f x = 0) :
    ∃ F last, RunData ω U Z H F last := by
  obtain ⟨D, last, hD, _, horder, hpay⟩ := Sandpile.Extremal.run_exists_last_order hr
  have _ : Nonempty V := ⟨o⟩
  let inv : Vertex d → V := Function.invFun loc
  have hi (x : V) : inv (loc x) = x := Function.leftInverse_invFun hinj x
  have active (x : V) (hx : loc x ∈ U) : loc x ∉ Z ↔ 0 < f x := by
    constructor
    · intro hn
      refine Nat.pos_of_ne_zero fun hf => hn ((hz _).mpr ⟨hx, ?_⟩)
      exact fun y hy => (congrArg f (hinj hy)).trans hf
    · intro hpos hzero
      exact hpos.ne' (((hz _).mp hzero).2 x rfl)
  have adj (x : V) (hall : ∀ y, bondAdj ω (loc x) y → y ∈ U) :
      U.filter (bondAdj ω (loc x)) = (G.adj x).toFinset.image loc := by
    ext z
    constructor
    · intro hz'
      obtain ⟨hzU, hbond⟩ := Finset.mem_filter.mp hz'
      obtain ⟨y, rfl, _⟩ := hU z hzU
      exact Finset.mem_image.mpr ⟨y, List.mem_toFinset.mpr ((hgraph x y).mpr hbond), rfl⟩
    · intro hz'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz'
      have hbond := (hgraph x y).mp (List.mem_toFinset.mp hy)
      exact Finset.mem_filter.mpr ⟨hall _ hbond, hbond⟩
  have deg (x : V) (hall : ∀ y, bondAdj ω (loc x) y → y ∈ U) :
      openDegreeOn ω U (loc x) = (G.adj x).length := by
    rw [openDegreeOn, adj x hall, Finset.card_image_of_injective _ hinj,
      List.toFinset_card_of_nodup (hnodup x)]
  refine ⟨f ∘ inv, last ∘ inv, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hzU
    obtain ⟨x, rfl, _⟩ := hU z hzU
    rw [Function.comp_apply, hi]
    exact active x hzU
  · intro z hz' w hw' heq
    obtain ⟨hzU, hnz⟩ := Finset.mem_sdiff.mp hz'
    obtain ⟨hwU, hnw⟩ := Finset.mem_sdiff.mp hw'
    obtain ⟨x, rfl, _⟩ := hU z hzU
    obtain ⟨y, rfl, _⟩ := hU w hwU
    simp only [Function.comp_apply, hi] at heq
    exact congrArg loc (horder x ((hD x).mpr ((active x hzU).mp hnz))
      y ((hD y).mpr ((active y hwU).mp hnw)) heq)
  · intro z hz'
    obtain ⟨hzU, hnz⟩ := Finset.mem_sdiff.mp hz'
    obtain ⟨x, rfl, hH⟩ := hU z hzU
    have hxD := (hD x).mpr ((active x hzU).mp hnz)
    simp only [openDegreeOn, Function.comp_apply, hi, hH]
    let B := (G.adj x).toFinset.filter (fun y => y ∈ D ∧ last x < last y)
    refine le_trans (Finset.card_le_card (t := B.image loc) ?_) ?_
    · intro w hw
      obtain ⟨hw', hbond⟩ := Finset.mem_filter.mp hw
      obtain ⟨hw'', hlt⟩ := Finset.mem_filter.mp hw'
      obtain ⟨hwU, hnw⟩ := Finset.mem_sdiff.mp hw''
      obtain ⟨y, rfl, _⟩ := hU w hwU
      rw [hi] at hlt
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((hgraph x y).mpr hbond),
        (hD y).mpr ((active y hwU).mp hnw), hlt⟩, rfl⟩
    · rw [Finset.card_image_of_injective _ hinj]
      have hbound := hpay x hxD
      rw [← List.sum_toFinset _ (hnodup x)] at hbound
      simpa only [Finset.sum_boole, Nat.cast_id, B] using hbound
  · intro z hzU hall
    obtain ⟨x, rfl, hH⟩ := hU z hzU
    rw [hH, deg x hall]
    exact hst x
  · intro z hzU hall
    obtain ⟨x, rfl, hH⟩ := hU z hzU
    have hx : x ≠ o := fun he => ho (he ▸ hzU)
    have hbal := hr.balance x
    rw [ite_eq_right hx, Nat.zero_add] at hbal
    rw [hH, deg x hall, adj x hall, Finset.sum_image hinj.injOn]
    simp only [Function.comp_apply, hi]
    rw [List.sum_toFinset f (hnodup x)]
    exact hbal

end Sandpile.Density.Shell

end

end Papers.sandpile_density
