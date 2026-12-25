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

public import Papers.sandpile_density.PortShellFrequency
public import Papers.sandpile_density.PortShellBulk
public import Papers.sandpile_density.PortShellInjective
public import Papers.sandpile_density.PortShellWindowLimit

/-!
# From complete attachments to the density inequality

A geometric window can also contain sites in finite components. Each
induced attachment lies entirely in an infinite component. We can therefore
count its translates in the geometric window and use the gain estimates on
the smaller set of percolating sites.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

open Finset Filter Topology

variable {d : ℕ}

open scoped Classical in
/-- The intersection of a finite window with the percolating sites. -/
noncomputable def percolatingSites (ω : Bond d → Bool) (W : Finset (Vertex d)) :
    Finset (Vertex d) :=
  W.filter fun x => ω ∈ infiniteReach opens Set.univ x

open scoped Classical in
@[simp] theorem mem_percolatingSites {ω : Bond d → Bool} {W : Finset (Vertex d)}
    {x : Vertex d} :
    x ∈ percolatingSites ω W ↔ x ∈ W ∧ ω ∈ infiniteReach opens Set.univ x :=
  Finset.mem_filter

open scoped Classical in
/-- Both gain bounds for a legal stabilization with source outside the
observed sites. All complete attachments enter the count. -/
theorem run_complete_window_bounds {V : Type*} [DecidableEq V]
    {G : Sandpile.Tip.Graph V} {o : V} {n t : ℕ} {h f : V → ℕ}
    {ω : Bond d → Bool} {W Z : Finset (Vertex d)} {H : Vertex d → ℕ}
    (loc : V → Vertex d) (hd : 2 ≤ d) (hinj : Function.Injective loc)
    (hnodup : ∀ x, (G.adj x).Nodup)
    (hr : Sandpile.Tip.Run G (fun x => if x = o then n else 0) h f t)
    (hst : Sandpile.Tip.Stable G h)
    (hgraph : ∀ x y, y ∈ G.adj x ↔ bondAdj ω (loc x) (loc y))
    (hU : ∀ z ∈ percolatingSites ω W, ∃ x, loc x = z ∧ H z = h x)
    (ho : loc o ∉ percolatingSites ω W)
    (hz : ∀ z, z ∈ Z ↔ z ∈ percolatingSites ω W ∧ ∀ x, loc x = z → f x = 0) :
    (∑ x ∈ percolatingSites ω W, H x) + (∑ i ∈ completePlacements ω W, i.1.deficit) ≤
      ∑ x ∈ percolatingSites ω W, openCapacity ω x ∧
    openEdgesOn ω (percolatingSites ω W) + (∑ i ∈ completePlacements ω W, i.1.excess) ≤
      (∑ x ∈ percolatingSites ω W, H x) + d * Z.card := by
  refine run_window_bounds loc hd hinj hnodup hr hst hgraph hU ho hz
    (fun _ hi => (mem_completePlacements hi).1) ?_
  intro i hi x hx
  obtain ⟨ha, hw⟩ := mem_completePlacements hi
  exact mem_percolatingSites.mpr ⟨hw hx, (i.1.packing.translate i.2).percolates ha x hx⟩

open scoped Classical in
/-- The density bounds follow when the untoppled fraction tends to zero.
The frequency hypothesis counts all possible roots of each attachment type. -/
theorem sharp_of_complete_windows
    (hd : 2 ≤ d) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hθ : 0 < escape p (0 : Vertex d) ∅)
    (ω : Bond d → Bool) (W Z : ℕ → Finset (Vertex d)) (H : ℕ → Vertex d → ℕ)
    (v : ℕ → ℝ) {m ρ : ℝ}
    (hv : ∀ᶠ n in atTop, 0 < v n)
    (hbounds : ∀ᶠ n in atTop,
      (∑ x ∈ percolatingSites ω (W n), H n x) +
        (∑ i ∈ completePlacements ω (W n), i.1.deficit) ≤
          ∑ x ∈ percolatingSites ω (W n), openCapacity ω x ∧
      openEdgesOn ω (percolatingSites ω (W n)) +
        (∑ i ∈ completePlacements ω (W n), i.1.excess) ≤
          (∑ x ∈ percolatingSites ω (W n), H n x) + d * (Z n).card)
    (hf : ∀ i : AttachmentIndex d,
      Tendsto (fun n => ((completeSites ω (W n) i).ncard : ℝ) / v n) atTop
        (𝓝 ((iidBonds (Bond d) p).real i.atOrigin)))
    (hh : Tendsto (fun n => ((∑ x ∈ percolatingSites ω (W n), H n x : ℕ) : ℝ) / v n)
      atTop (𝓝 ρ))
    (hk : Tendsto (fun n => ((∑ x ∈ percolatingSites ω (W n), openCapacity ω x : ℕ) : ℝ) / v n)
      atTop (𝓝 (escape p (0 : Vertex d) ∅ * (2 * m - 1))))
    (hb : Tendsto (fun n => (openEdgesOn ω (percolatingSites ω (W n)) : ℝ) / v n)
      atTop (𝓝 (escape p (0 : Vertex d) ∅ * m)))
    (hz : Tendsto (fun n => ((Z n).card : ℝ) / v n) atTop (𝓝 0)) :
    m + g d 4 p * B d p + g d 8 p * C d p ≤ lower d p m ∧
    lower d p m ≤ ρ / escape p (0 : Vertex d) ∅ ∧
    ρ / escape p (0 : Vertex d) ∅ ≤ upper d p m ∧
    upper d p m ≤ 2 * m - 1 - g d 4 p * A d p -
      min 2 (1 - (p : ℝ))⁻¹ * g d 8 p * C d p := by
  obtain ⟨hl, hs⟩ := complete_gain_limits p ω W v hf
  refine sharp_of_window_limits hd p hp hp' hθ v
    (fun n => ((∑ x ∈ percolatingSites ω (W n), H n x : ℕ) : ℝ))
    (fun n => ((∑ x ∈ percolatingSites ω (W n), openCapacity ω x : ℕ) : ℝ))
    (fun n => (openEdgesOn ω (percolatingSites ω (W n)) : ℝ))
    (fun n => ((Z n).card : ℝ))
    (fun n => ((∑ i ∈ completePlacements ω (W n), i.1.excess : ℕ) : ℝ))
    (fun n => ((∑ i ∈ completePlacements ω (W n), i.1.deficit : ℕ) : ℝ))
    hv ?_ hh hk hb hz hl hs
  filter_upwards [hbounds] with n hn
  exact_mod_cast hn

open scoped Classical in
/-- A local density estimate retains the cost of the untoppled sites even
when their normalized count does not converge. -/
theorem local_of_complete_windows
    (hd : 2 ≤ d) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hθ : 0 < escape p (0 : Vertex d) ∅)
    (ω : Bond d → Bool) (W Z : ℕ → Finset (Vertex d)) (H : ℕ → Vertex d → ℕ)
    (v : ℕ → ℝ) {m ρ : ℝ}
    (hv : ∀ᶠ n in atTop, 0 < v n)
    (hbounds : ∀ᶠ n in atTop,
      (∑ x ∈ percolatingSites ω (W n), H n x) +
        (∑ i ∈ completePlacements ω (W n), i.1.deficit) ≤
          ∑ x ∈ percolatingSites ω (W n), openCapacity ω x ∧
      openEdgesOn ω (percolatingSites ω (W n)) +
        (∑ i ∈ completePlacements ω (W n), i.1.excess) ≤
          (∑ x ∈ percolatingSites ω (W n), H n x) + d * (Z n).card)
    (hf : ∀ i : AttachmentIndex d,
      Tendsto (fun n => ((completeSites ω (W n) i).ncard : ℝ) / v n) atTop
        (𝓝 ((iidBonds (Bond d) p).real i.atOrigin)))
    (hh : Tendsto (fun n => ((∑ x ∈ percolatingSites ω (W n), H n x : ℕ) : ℝ) / v n)
      atTop (𝓝 ρ))
    (hk : Tendsto (fun n => ((∑ x ∈ percolatingSites ω (W n), openCapacity ω x : ℕ) : ℝ) / v n)
      atTop (𝓝 (escape p (0 : Vertex d) ∅ * (2 * m - 1))))
    (hb : Tendsto (fun n => (openEdgesOn ω (percolatingSites ω (W n)) : ℝ) / v n)
      atTop (𝓝 (escape p (0 : Vertex d) ∅ * m)))
    (hz : IsBoundedUnder (· ≤ ·) atTop (fun n => ((Z n).card : ℝ) / v n)) :
    escape p (0 : Vertex d) ∅ * lower d p m ≤
      ρ + (d : ℝ) * liminf (fun n => ((Z n).card : ℝ) / v n) atTop ∧
    ρ ≤ escape p (0 : Vertex d) ∅ * upper d p m := by
  obtain ⟨hl, hs⟩ := complete_gain_limits p ω W v hf
  refine local_of_window_limits hd p hp hp' hθ v
    (fun n => ((∑ x ∈ percolatingSites ω (W n), H n x : ℕ) : ℝ))
    (fun n => ((∑ x ∈ percolatingSites ω (W n), openCapacity ω x : ℕ) : ℝ))
    (fun n => (openEdgesOn ω (percolatingSites ω (W n)) : ℝ))
    (fun n => ((Z n).card : ℝ))
    (fun n => ((∑ i ∈ completePlacements ω (W n), i.1.excess : ℕ) : ℝ))
    (fun n => ((∑ i ∈ completePlacements ω (W n), i.1.deficit : ℕ) : ℝ))
    hv ?_ hh hk hb hz hl hs
  filter_upwards [hbounds] with n hn
  exact_mod_cast hn

end Sandpile.Density.Shell

end

end Papers.sandpile_density
