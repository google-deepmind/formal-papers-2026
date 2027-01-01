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

public import Papers.sandpile_density.PortShellMatrix

/-!
# Stable heights and open capacity

A stable site can hold at most one grain fewer than its open degree.
At the boundary of an observation region this degree can count bonds
to sites outside the region. At every nonroot of an attachment, all
open bonds stay in the shape, so the capacity is read from its matrix.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell


variable {d : ℕ}

open scoped Classical in
/-- The maximum stable height at a nonisolated site, with value zero at
an isolated site. -/
noncomputable def openCapacity (ω : Bond d → Bool) (x : Vertex d) : ℕ :=
  {e : Bond d | x ∈ e.val ∧ ω e = true}.ncard - 1

open scoped Classical in
/-- A finite region containing all open neighbours gives the full capacity. -/
theorem openCapacity_eq_of_cover {ω : Bond d → Bool} {x : Vertex d}
    {A : Finset (Vertex d)} (hx : x ∈ A) (hall : ∀ y, bondAdj ω x y → y ∈ A) :
    openCapacity ω x = openDegreeOn ω A x - 1 := by
  have heq : {e : Bond d | x ∈ e.val ∧ ω e = true} =
      {e : Bond d | ((∀ z ∈ e.val, z ∈ A) ∧ ω e = true) ∧ x ∈ e.val} := by
    ext e
    refine ⟨fun h => ⟨⟨?_, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    obtain ⟨u, v, huv, _⟩ := e.property
    intro z hz
    have hm : x ∈ s(u, v) := huv ▸ h.1
    rw [huv] at hz
    rcases Sym2.mem_iff.mp hm with rfl | rfl <;> rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hx
    · exact hall _ ⟨e, huv, h.2⟩
    · exact hall _ ⟨e, huv.trans Sym2.eq_swap, h.2⟩
    · exact hx
  rw [openCapacity, openDegreeOn_eq_ncard ω hx, heq]

open scoped Classical in
private theorem finite_neighborhood (x : Vertex d) :
    ∃ A : Finset (Vertex d), x ∈ A ∧ ∀ y, neighbor x y → y ∈ A := by
  let step (a : Fin d × Bool) :=
    Function.update x a.1 (x a.1 + if a.2 then 1 else -1)
  refine ⟨insert x (Finset.univ.image step), Finset.mem_insert_self _ _, ?_⟩
  rintro y ⟨i, hi, hrest⟩
  refine Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(i, decide (x i < y i)), Finset.mem_univ _, ?_⟩)
  funext j
  by_cases hj : j = i
  · subst j
    simp only [step, Function.update_self, decide_eq_true_eq]
    split <;> omega
  · simpa only [step, Function.update_of_ne hj] using hrest j hj

open scoped Classical in
/-- Stability bounds the observed heights by full open capacities even if
the graph contains only some of the open neighbours of each site. -/
theorem run_capacity {d : ℕ} {V : Type*} [DecidableEq V] {ω : Bond d → Bool}
    {U : Finset (Vertex d)} {G : Sandpile.Tip.Graph V} {h : V → ℕ} {H : Vertex d → ℕ}
    (loc : V → Vertex d) (hinj : Function.Injective loc)
    (hnodup : ∀ x, (G.adj x).Nodup) (hst : Sandpile.Tip.Stable G h)
    (hgraph : ∀ x y, y ∈ G.adj x ↔ bondAdj ω (loc x) (loc y))
    (hU : ∀ z ∈ U, ∃ x, loc x = z ∧ H z = h x) :
    ∀ z ∈ U, H z ≤ openCapacity ω z := by
  intro z hz
  obtain ⟨x, rfl, hH⟩ := hU z hz
  obtain ⟨A, hx, hall⟩ := finite_neighborhood (loc x)
  have hopen (y) (hy : bondAdj ω (loc x) y) := hall y (bondAdj_neighbor hy)
  have hsub : (G.adj x).toFinset.image loc ⊆ A.filter (bondAdj ω (loc x)) := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    have he := (hgraph x w).mp (List.mem_toFinset.mp hw)
    exact Finset.mem_filter.mpr ⟨hopen _ he, he⟩
  have hdeg := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, List.toFinset_card_of_nodup (hnodup x)] at hdeg
  rw [hH, openCapacity_eq_of_cover hx hopen, openDegreeOn]
  have := hst x
  omega

open scoped Classical in
/-- The nonroots of an induced attachment have no open bonds leaving it. -/
theorem capacity_on_shape {d : ℕ} {ω : Bond d → Bool} {r : Vertex d}
    {S : Finset (Vertex d)} (ha : ω ∈ inducedAttachment r S) (_hr : r ∉ S)
    {x : Vertex d} (hx : x ∈ S) :
    openCapacity ω x = openDegreeOn ω (insert r S) x - 1 :=
  openCapacity_eq_of_cover (Finset.mem_insert_of_mem hx) fun _ hy =>
    Finset.mem_insert.mpr (attachment_bond_mem ha hx hy).symm

open scoped Classical in
/-- On sites of positive degree, subtraction of one in the integer
matrix and in the natural-valued lattice capacity agree. -/
theorem ShapeMap.capacity {d n : ℕ} {G : Sandpile.Duality.Network (Fin n)}
    {r : Vertex d} {S : Finset (Vertex d)} {φ : Fin n → Vertex d} {ω : Bond d → Bool}
    (hm : ShapeMap G r S φ) (ha : ω ∈ inducedAttachment r S)
    (hG : ∀ i, 0 ≤ G.capacity i) :
    Sandpile.Duality.total G.sites G.capacity = ((∑ x ∈ S, openCapacity ω x) : ℤ) := by
  rw [← hm.total (openCapacity ω)]
  apply congrArg (Sandpile.Duality.total G.sites)
  funext i
  have hi := hG i
  have hdeg := hm.degree ha (U := insert r S) (Finset.Subset.refl _) i
  rw [Sandpile.Duality.Network.capacity, hdeg] at hi ⊢
  rw [capacity_on_shape ha hm.root_out (hm.mem i)]
  omega

end Sandpile.Density.Shell

end

end Papers.sandpile_density
