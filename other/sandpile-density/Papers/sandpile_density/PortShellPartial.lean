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

public import Papers.sandpile_density.PortExtremalGraph
public import Papers.sandpile_density.PortShellEdges

/-!
# Untoppled vertices around an attachment

A toppled vertex is joined to the source by a path of toppled vertices.
Such a path can enter the nonroots only through the root. A vertex that
never fires keeps all incoming grains, including at least one for each
distinct toppled neighbour. Both facts hold at any time during a legal run.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell


variable {d : ℕ} {V : Type*} [DecidableEq V]

open scoped Classical in
/-- If the root did not topple, no nonroot in the attachment toppled. -/
theorem run_untoppled_root {ω : Bond d → Bool} {U Z : Finset (Vertex d)}
    {r : Vertex d} {S : Finset (Vertex d)} {G : Sandpile.Tip.Graph V} {o : V}
    {n t : ℕ} {h f : V → ℕ} (loc : V → Vertex d)
    (hr : Sandpile.Tip.Run G (fun x => if x = o then n else 0) h f t)
    (hgraph : ∀ x, ∀ y ∈ G.adj x, bondAdj ω (loc x) (loc y)) (ho : loc o ∉ U)
    (hz : ∀ z, z ∈ Z ↔ z ∈ U ∧ ∀ x, loc x = z → f x = 0)
    (hatt : ω ∈ inducedAttachment r S) (hS : S ⊆ U) (hrZ : r ∈ Z) : S ⊆ Z := by
  obtain ⟨D, hD, hreach, _⟩ := Sandpile.Extremal.run_toppled_reachable hr
  have avoid : ∀ x, Sandpile.Extremal.ReachIn G D o x → loc x ∉ S := by
    intro x hpath
    induction hpath with
    | refl _ => exact fun hx => ho (hS hx)
    | @step y z prev hyz _ ih =>
      intro hzS
      obtain ⟨e, he, heopen⟩ := hgraph y z hyz
      have hy : loc y ∈ e.val := by rw [he]; exact Sym2.mem_mk_left _ _
      have hz' : loc z ∈ e.val := by rw [he]; exact Sym2.mem_mk_right _ _
      have hin : e ∈ internal r S := (hatt.1 e ⟨loc z, hz', hzS⟩).mp heopen
      rcases hin (loc y) hy with hyS | hyr
      · exact ih hyS
      · exact ((hD y).mp prev.mem_right).ne' (((hz r).mp hrZ).2 y hyr)
  intro z hzS
  refine (hz z).mpr ⟨hS hzS, ?_⟩
  intro x hx
  by_contra hf
  exact avoid x (hreach x ((hD x).mpr (Nat.pos_of_ne_zero hf))) (hx ▸ hzS)

open scoped Classical in
private theorem active_image_card_le (loc : V → Vertex d) (f : V → ℕ) (l : List V) :
    ((l.toFinset.filter (fun y => 0 < f y)).image loc).card ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [List.toFinset_cons, Finset.filter_insert, List.map_cons, List.sum_cons]
    split_ifs with h
    · rw [Finset.image_insert]
      have hcard := Finset.card_insert_le (loc y)
        ((ys.toFinset.filter (fun y => 0 < f y)).image loc)
      omega
    · omega

open scoped Classical in
/-- At every untoppled vertex, count at least one retained grain from
each distinct toppled neighbour in the observed region. -/
theorem run_untoppled_retained {ω : Bond d → Bool} {U Z : Finset (Vertex d)}
    {G : Sandpile.Tip.Graph V} {o : V} {n t : ℕ} {h f : V → ℕ} (loc : V → Vertex d)
    (hr : Sandpile.Tip.Run G (fun x => if x = o then n else 0) h f t)
    (hgraph' : ∀ x y, bondAdj ω (loc x) (loc y) → y ∈ G.adj x)
    (hz : ∀ z, z ∈ Z ↔ z ∈ U ∧ ∀ x, loc x = z → f x = 0) :
    ∀ x, loc x ∈ Z → openDegreeOn ω (U \ Z) (loc x) ≤ h x := by
  intro x hx
  have hx0 : f x = 0 := ((hz _).mp hx).2 x rfl
  have hbal := hr.balance x
  rw [hx0, Nat.zero_mul, Nat.add_zero] at hbal
  have hsub : ((U \ Z).filter (bondAdj ω (loc x))) ⊆
      (((G.adj x).toFinset.filter (fun y => 0 < f y)).image loc) := by
    intro z hmem
    obtain ⟨hz', hbond⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hzU, hzZ⟩ := Finset.mem_sdiff.mp hz'
    have hpos : ¬ ∀ y, loc y = z → f y = 0 := fun hy => hzZ ((hz z).mpr ⟨hzU, hy⟩)
    push Not at hpos
    obtain ⟨y, hy, hfy⟩ := hpos
    refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨?_, Nat.pos_of_ne_zero hfy⟩, hy⟩
    exact List.mem_toFinset.mpr (hgraph' x y (by rw [hy]; exact hbond))
  unfold openDegreeOn
  exact (Finset.card_le_card hsub).trans
    ((active_image_card_le loc f (G.adj x)).trans (by omega))

end Sandpile.Density.Shell

end

end Papers.sandpile_density
