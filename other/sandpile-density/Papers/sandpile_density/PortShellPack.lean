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

public import Papers.sandpile_density.PortShellDisjoint

/-!
# Adding gains over a finite collection of attachments

Use one index for each rooted set of nonroots. Distinct indices need
only describe distinct rooted sets. The geometry and bond events then
give exact additivity for sums over sites and over internal bonds.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell


variable {d : ℕ} {ι : Type*} {ω : Bond d → Bool} {I : Finset ι}
    {r : ι → Vertex d} {S : ι → Finset (Vertex d)}

open scoped Classical in
/-- A finite family of attachments in one percolation configuration, indexed
without repetitions. The root and nonroots are the data being counted. -/
structure AttachmentFamily (ω : Bond d → Bool) (I : Finset ι)
    (r : ι → Vertex d) (S : ι → Finset (Vertex d)) : Prop where
  shape : ∀ i ∈ I, ∃ C, PackingShape (r i) C (S i)
  occurs : ∀ i ∈ I, ω ∈ inducedAttachment (r i) (S i)
  distinct : Set.InjOn (fun i => (r i, S i)) ↑I

open scoped Classical in
/-- All lattice bonds with both endpoints in the rooted set are finite in number. -/
theorem finite_internal (x : Vertex d) (U : Finset (Vertex d)) : (internal x U).Finite := by
  let V := insert x U
  apply Set.Finite.of_finite_image (f := fun e : Bond d => e.val) _ (Subtype.val_injective.injOn)
  apply (((V.finite_toSet).prod (V.finite_toSet)).image
      (fun z : Vertex d × Vertex d => s(z.1, z.2))).subset
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨a, b, h, _⟩ := e.property
  refine ⟨(a, b), ⟨Finset.mem_insert.mpr (he a ?_).symm,
    Finset.mem_insert.mpr (he b ?_).symm⟩, h.symm⟩
  · rw [h]; exact Sym2.mem_mk_left _ _
  · rw [h]; exact Sym2.mem_mk_right _ _

open scoped Classical in
/-- The finite set of internal bonds of the rooted shape. -/
noncomputable def shapeBonds (x : Vertex d) (U : Finset (Vertex d)) : Finset (Bond d) :=
  (finite_internal x U).toFinset

@[simp] theorem mem_shapeBonds {x : Vertex d} {U : Finset (Vertex d)} {e : Bond d} :
    e ∈ shapeBonds x U ↔ e ∈ internal x U :=
  Set.Finite.mem_toFinset _

namespace AttachmentFamily

open scoped Classical in
theorem disjoint (h : AttachmentFamily ω I r S) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (hne : i ≠ j) :
    Disjoint (S i) (S j) ∧ Disjoint (internal (r i) (S i)) (internal (r j) (S j)) := by
  obtain ⟨_, A⟩ := h.shape i hi
  obtain ⟨_, B⟩ := h.shape j hj
  exact A.disjoint B (h.occurs i hi) (h.occurs j hj)
    (fun he => hne (h.distinct hi hj he))

open scoped Classical in
/-- The sum over all nonroots contains each site exactly once. -/
theorem sum_sites (h : AttachmentFamily ω I r S) {M : Type*} [AddCommMonoid M]
    (f : Vertex d → M) :
    ∑ x ∈ I.biUnion S, f x = ∑ i ∈ I, ∑ x ∈ S i, f x := by
  apply Finset.sum_biUnion
  exact fun _ hi _ hj hij => (h.disjoint hi hj hij).1

open scoped Classical in
/-- All internal bonds are open, including those incident to the root. -/
theorem open_bonds (h : AttachmentFamily ω I r S)
    {e : Bond d} (he : e ∈ I.biUnion (fun i => shapeBonds (r i) (S i))) : ω e = true := by
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
  have ht := mem_shapeBonds.mp he
  apply ((h.occurs i hi).1 e ?_).mpr ht
  obtain ⟨x, y, hxy, k, hk, _⟩ := e.property
  have hx : x ∈ e.val := by rw [hxy]; exact Sym2.mem_mk_left _ _
  have hy : y ∈ e.val := by rw [hxy]; exact Sym2.mem_mk_right _ _
  rcases ht x hx with hxS | hxS
  · exact ⟨x, hx, hxS⟩
  rcases ht y hy with hyS | hyS
  · exact ⟨y, hy, hyS⟩
  rw [hxS, hyS, sub_self] at hk
  simp at hk

open scoped Classical in
/-- Bond sums add, even across several attachments with the same root. -/
theorem sum_bonds (h : AttachmentFamily ω I r S) {M : Type*} [AddCommMonoid M]
    (g : Bond d → M) :
    ∑ e ∈ I.biUnion (fun i => shapeBonds (r i) (S i)), g e =
      ∑ i ∈ I, ∑ e ∈ shapeBonds (r i) (S i), g e := by
  apply Finset.sum_biUnion
  intro i hi j hj hij
  exact Finset.disjoint_left.mpr fun _ he hf =>
    Set.disjoint_left.mp (h.disjoint hi hj hij).2 (mem_shapeBonds.mp he) (mem_shapeBonds.mp hf)

open scoped Classical in
/-- Aggregate a local gain paid for by a nonnegative site weight in a box.
For the upper density bound the weight is unused stable capacity. -/
theorem gain_le_sum (h : AttachmentFamily ω I r S)
    {U : Finset (Vertex d)} (hU : ∀ i ∈ I, S i ⊆ U)
    (w : Vertex d → ℝ) (hw : ∀ x ∈ U, 0 ≤ w x)
    (gain : ι → ℝ) (hg : ∀ i ∈ I, gain i ≤ ∑ x ∈ S i, w x) :
    ∑ i ∈ I, gain i ≤ ∑ x ∈ U, w x := by
  have hsub : I.biUnion S ⊆ U := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact hU i hi hxi
  calc
    _ ≤ ∑ i ∈ I, ∑ x ∈ S i, w x := Finset.sum_le_sum hg
    _ = ∑ x ∈ I.biUnion S, w x := (h.sum_sites w).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hw x hx)

open scoped Classical in
/-- The finite-volume upper bound from stability and the individual deficits. -/
theorem mass_upper (h : AttachmentFamily ω I r S)
    {U : Finset (Vertex d)} (hU : ∀ i ∈ I, S i ⊆ U)
    (height capacity : Vertex d → ℝ) (hstable : ∀ x ∈ U, height x ≤ capacity x)
    (deficit : ι → ℝ)
    (hdef : ∀ i ∈ I, ∑ x ∈ S i, height x ≤ (∑ x ∈ S i, capacity x) - deficit i) :
    ∑ x ∈ U, height x ≤ (∑ x ∈ U, capacity x) - ∑ i ∈ I, deficit i := by
  have hlocal : ∀ i ∈ I, deficit i ≤ ∑ x ∈ S i, (capacity x - height x) := by
    intro i hi
    rw [Finset.sum_sub_distrib]
    linarith only [hdef i hi]
  have htotal := h.gain_le_sum hU (fun x => capacity x - height x)
    (fun x hx => sub_nonneg.mpr (hstable x hx)) deficit hlocal
  rw [Finset.sum_sub_distrib] at htotal
  linarith only [htotal]

end AttachmentFamily

end Sandpile.Density.Shell

end

end Papers.sandpile_density
