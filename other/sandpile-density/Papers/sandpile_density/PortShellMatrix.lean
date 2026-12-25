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
# Lattice sums and the reduced attachment matrix

The labels in a shape map enumerate the nonroot sites once. Each row of
the reduced matrix therefore sums over open neighbours in the attachment.
Including the exit term accounts for the root. No other site can contribute,
even when the surrounding observed set is strictly larger.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

open Sandpile.Duality

variable {d n : ℕ} {G : Network (Fin n)} {r : Vertex d} {S : Finset (Vertex d)}
  {φ : Fin n → Vertex d} {ω : Bond d → Bool} {U : Finset (Vertex d)}

open scoped Classical in
private theorem listSum_nodup (l : List (Fin n)) (f : Fin n → ℤ) (hl : l.Nodup) :
    (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hl
    have ha' : a ∉ l.toFinset := by simpa using ha
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha', ih hn]

open scoped Classical in
/-- Every label belongs to the nonroot set. -/
theorem ShapeMap.mem (hm : ShapeMap G r S φ) (i : Fin n) : φ i ∈ S := by
  rw [← hm.image]
  exact Finset.mem_image_of_mem φ (Finset.mem_univ _)

open scoped Classical in
private theorem ShapeMap.sum (hm : ShapeMap G r S φ) (f : Vertex d → ℤ) :
    Sandpile.Duality.total G.sites (fun i => f (φ i)) = ∑ x ∈ S, f x := by
  have hall : G.sites.toFinset = Finset.univ := by
    ext i
    simp [G.cover i]
  rw [Sandpile.Duality.total, listSum_nodup _ _ G.nodup, hall, ← hm.image,
    Finset.sum_image hm.inj.injOn]

open scoped Classical in
theorem ShapeMap.total (hm : ShapeMap G r S φ) (H : Vertex d → ℕ) :
    Sandpile.Duality.total G.sites (fun i => (H (φ i) : ℤ)) = ((∑ x ∈ S, H x) : ℤ) := by
  simpa only [Nat.cast_sum] using hm.sum (fun x => (H x : ℤ))

open scoped Classical in
/-- The nonroots have no open neighbours outside the observed set. -/
theorem ShapeMap.neighbors (hm : ShapeMap G r S φ) (ha : ω ∈ inducedAttachment r S)
    (hsub : insert r S ⊆ U) (i : Fin n) (y : Vertex d)
    (hy : bondAdj ω (φ i) y) : y ∈ U := by
  apply hsub
  exact Finset.mem_insert.mpr (attachment_bond_mem ha (hm.mem i) hy).symm

open scoped Classical in
/-- Within the attachment lattice adjacency is equivalent to open adjacency. -/
theorem ShapeMap.adj (hm : ShapeMap G r S φ) (ha : ω ∈ inducedAttachment r S)
    (i : Fin n) {y : Vertex d} (hy : y ∈ insert r S) :
    bondAdj ω (φ i) y ↔ neighbor (φ i) y := by
  refine ⟨bondAdj_neighbor, fun h => ?_⟩
  let e : Bond d := ⟨s(φ i, y), φ i, y, rfl, h⟩
  refine ⟨e, rfl, (ha.1 e ⟨φ i, Sym2.mem_mk_left _ _, hm.mem i⟩).mpr ?_⟩
  intro z hz
  change z ∈ s(φ i, y) at hz
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact Or.inl (hm.mem i)
  · exact (Finset.mem_insert.mp hy).symm

open scoped Classical in
/-- A weighted sum over the internal bonds in a row of the reduced matrix. -/
theorem ShapeMap.internalRow (hm : ShapeMap G r S φ) (ha : ω ∈ inducedAttachment r S)
    (i : Fin n) (f : Vertex d → ℤ) :
    Sandpile.Duality.total G.sites (fun j => (G.bonds i j : ℤ) * f (φ j)) =
      ∑ y ∈ S.filter (bondAdj ω (φ i)), f y := by
  rw [Finset.sum_filter, ← hm.sum]
  apply congrArg (Sandpile.Duality.total G.sites)
  funext j
  rw [hm.bonds, hm.adj ha i (Finset.mem_insert_of_mem (hm.mem j))]
  split <;> simp

open scoped Classical in
/-- The root term completes the row sum over all open neighbours. -/
theorem ShapeMap.fullRow (hm : ShapeMap G r S φ) (ha : ω ∈ inducedAttachment r S)
    (hsub : insert r S ⊆ U) (i : Fin n) (f : Vertex d → ℤ) :
    (G.exits i : ℤ) * f r +
      Sandpile.Duality.total G.sites (fun j => (G.bonds i j : ℤ) * f (φ j)) =
        ∑ y ∈ U.filter (bondAdj ω (φ i)), f y := by
  have heq : U.filter (bondAdj ω (φ i)) = (insert r S).filter (bondAdj ω (φ i)) := by
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, hy⟩
      exact ⟨Finset.mem_insert.mpr (attachment_bond_mem ha (hm.mem i) hy).symm, hy⟩
    · exact fun h => ⟨hsub h.1, h.2⟩
  rw [heq, hm.internalRow ha, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_insert hm.root_out, hm.exits, hm.adj ha i (Finset.mem_insert_self _ _)]
  split <;> simp

open scoped Classical in
theorem ShapeMap.degree (hm : ShapeMap G r S φ) (ha : ω ∈ inducedAttachment r S)
    (hsub : insert r S ⊆ U) (i : Fin n) :
    (G.exits i : ℤ) + Sandpile.Duality.total G.sites (fun j => (G.bonds i j : ℤ)) =
      (openDegreeOn ω U (φ i) : ℤ) := by
  simpa [openDegreeOn] using hm.fullRow ha hsub i (fun _ => 1)

open scoped Classical in
/-- Internal degrees count every open edge of the nonroot set twice. -/
theorem ShapeMap.edges (hm : ShapeMap G r S φ) (ha : ω ∈ inducedAttachment r S) :
    Sandpile.Attachments.internalEdges G = (openEdgesOn ω S : ℤ) := by
  have hi (i : Fin n) :
      Sandpile.Duality.total G.sites (fun j => (G.bonds i j : ℤ)) =
        (openDegreeOn ω S (φ i) : ℤ) := by
    simpa [openDegreeOn] using hm.internalRow ha i (fun _ => 1)
  unfold Sandpile.Attachments.internalEdges
  simp_rw [hi]
  rw [hm.total (openDegreeOn ω S), ← Nat.cast_sum, openDegreeOn_sum]
  omega

end Sandpile.Density.Shell

end

end Papers.sandpile_density
