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

public import Papers.sandpile_density.PortShellToppled
public import Papers.sandpile_density.PortShellLocal
public import Papers.sandpile_density.PortShellRun
public import Papers.sandpile_density.PortShellCanonical
public import Papers.sandpile_density.PortShellCorrection

/-!
# Finite-window height bounds for a single-source stabilization

The count may use any family of canonical placements wholly contained in
the observed set. Each selected attachment is checked directly against
the open bonds. Only the lower bound incurs a cost for sites that have
not toppled, and this cost is at most d grains per such site.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

open Finset

variable {d : ℕ} {ω : Bond d → Bool} {U Z : Finset (Vertex d)} {H : Vertex d → ℕ}
    {I : Finset (AttachmentIndex d × Vertex d)}

open scoped Classical in
/-- Both finite inequalities, with no hypothesis of full toppling.
The graph is the open bond graph on the labelled sites of the run. -/
theorem run_window_bounds {V : Type*} [DecidableEq V]
    {G : Sandpile.Tip.Graph V} {o : V} {n t : ℕ} {h f : V → ℕ}
    (loc : V → Vertex d) (hd : 2 ≤ d) (hinj : Function.Injective loc)
    (hnodup : ∀ x, (G.adj x).Nodup)
    (hr : Sandpile.Tip.Run G (fun x => if x = o then n else 0) h f t)
    (hst : Sandpile.Tip.Stable G h)
    (hgraph : ∀ x y, y ∈ G.adj x ↔ bondAdj ω (loc x) (loc y))
    (hU : ∀ z ∈ U, ∃ x, loc x = z ∧ H z = h x)
    (ho : loc o ∉ U)
    (hz : ∀ z, z ∈ Z ↔ z ∈ U ∧ ∀ x, loc x = z → f x = 0)
    (ha : ∀ i ∈ I, ω ∈ inducedAttachment (i.1.root + i.2)
      (i.1.nonroots.image (fun z => z + i.2)))
    (hsub : ∀ i ∈ I, insert (i.1.root + i.2) (i.1.nonroots.image (fun z => z + i.2)) ⊆ U) :
    (∑ x ∈ U, H x) + (∑ i ∈ I, i.1.deficit) ≤ ∑ x ∈ U, openCapacity ω x ∧
    openEdgesOn ω U + (∑ i ∈ I, i.1.excess) ≤ (∑ x ∈ U, H x) + d * Z.card := by
  let root (i : AttachmentIndex d × Vertex d) := i.1.root + i.2
  let sites (i : AttachmentIndex d × Vertex d) := i.1.nonroots.image (fun z => z + i.2)
  let core (i : AttachmentIndex d × Vertex d) := i.1.core.image (fun z => z + i.2)
  have hp := canonicalFamily ha
  have hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (sites i) (sites j) :=
    fun _ hi _ hj hne => (hp.disjoint hi hj hne).1
  obtain ⟨F, last, hrun⟩ := run_data loc hinj hnodup hr hst hgraph hU ho hz
  have gains (i : AttachmentIndex d × Vertex d) (hi : i ∈ I) :=
    i.1.gains i.2 hrun (ha i hi) (hsub i hi)
  constructor
  · have hcap := run_capacity loc hinj hnodup hst hgraph hU
    exact sum_disjoint_improvements U I sites (fun i => i.1.deficit) H (openCapacity ω)
      (fun i hi => (subset_insert _ _).trans (hsub i hi))
      hdisj hcap (fun i hi => (gains i hi).1)
  · have hshape (i : AttachmentIndex d × Vertex d) (_ : i ∈ I) :
        lossShape (root i) (sites i) i.1.excess :=
      (lossShape_translate _ _ _ _).mpr i.1.loss
    have hpack (i : AttachmentIndex d × Vertex d) (_ : i ∈ I) :
        PackingShape (root i) (core i) (sites i) := i.1.packing.translate i.2
    have hdistinct : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (root i, sites i) ≠ (root j, sites j) :=
      fun _ hi _ hj hne he => hne (hp.distinct hi hj he)
    apply run_attachment_correction loc hd hr hgraph hU ho hz ha hsub hshape hpack hdistinct
    exact all_toppled_bound hrun ha hsub hdisj
      (fun i hi hf => ((gains i hi).2 hf).ge)

end Sandpile.Density.Shell

end

end Papers.sandpile_density
