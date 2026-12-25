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

public import Papers.sandpile_density.PortShellBudget
public import Papers.sandpile_density.PortShellEdges

/-!
# The cost of losing an attachment in an untoppled region

Write `Z` for the vertices of the observation box that have never toppled.
An omitted attachment can charge only its nonroots in `Z`. The available
charge at each vertex counts missing bond ends, so two units of charge
correspond to one grain. Counting ends keeps all computations integral.

When the root lies in `Z` the entire attachment is untoppled. The count of
its internal bonds controls the charge. When the root has toppled we use
the missing bond ends in each coordinate direction of the remaining piece.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

open Finset

variable {d : ℕ} {ω : Bond d → Bool} {r : Vertex d} {S Z : Finset (Vertex d)} {L : ℕ}

open scoped Classical in
/-- Number of lattice bond ends at `x` not joined to an open neighbor inside `Z`. -/
noncomputable def missingEnds (ω : Bond d → Bool) (Z : Finset (Vertex d)) (x : Vertex d) : ℕ :=
  2 * d - openDegreeOn ω Z x

open scoped Classical in
theorem openDegreeOn_le_lattice (ω : Bond d → Bool) (Z : Finset (Vertex d)) (x : Vertex d) :
    openDegreeOn ω Z x ≤ (Z.filter (neighbor x)).card := by
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hyZ, hxy⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hyZ, bondAdj_neighbor hxy⟩

open scoped Classical in
theorem missingEnds_sum (ω : Bond d → Bool) (Z A : Finset (Vertex d)) :
    (∑ x ∈ A, missingEnds ω Z x) + (∑ x ∈ A, openDegreeOn ω Z x) = 2 * d * A.card := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ ∈ A, 2 * d := by
      refine Finset.sum_congr rfl fun x _ => ?_
      exact Nat.sub_add_cancel ((openDegreeOn_le_lattice ω Z x).trans (lattice_degree_le Z x))
    _ = _ := by simp [Nat.mul_comm]

open scoped Classical in
/-- Every open bond incident to a nonroot stays in the attachment. -/
theorem attachment_bond_mem (ha : ω ∈ inducedAttachment r S)
    {x y : Vertex d} (hx : x ∈ S) (hxy : bondAdj ω x y) : y ∈ S ∨ y = r := by
  obtain ⟨e, he, hop⟩ := hxy
  have hint := (ha.1 e ⟨x, by rw [he]; exact Sym2.mem_mk_left _ _, hx⟩).mp hop
  exact hint y (by rw [he]; exact Sym2.mem_mk_right _ _)

open scoped Classical in
/-- If the root is untoppled we may count all the internal bonds, even
those incident to the root, without exceeding the available allowance. -/
theorem loss_at_untoppled_root (hd : 2 ≤ d) (ha : ω ∈ inducedAttachment r S)
    (hshape : lossShape r S L) (hfull : S ⊆ Z) :
    2 * L ≤ ∑ x ∈ S ∩ Z, missingEnds ω Z x := by
  rw [Finset.inter_eq_left.mpr hfull]
  have hdeg : (∑ x ∈ S, openDegreeOn ω Z x) ≤ 2 * (internal r S).ncard := by
    calc
      _ ≤ ∑ x ∈ S, ((insert r S).filter (neighbor x)).card := by
        refine Finset.sum_le_sum fun x hx => Finset.card_le_card ?_
        intro y hy
        obtain ⟨_, hxy⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (attachment_bond_mem ha hx hxy).symm,
          bondAdj_neighbor hxy⟩
      _ ≤ ∑ x ∈ insert r S, ((insert r S).filter (neighbor x)).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_insert _ _)
      _ = _ := lattice_degree_sum_eq r S hshape.1
  have hcap := hshape.2.2.trans (Nat.mul_le_mul_right S.card hd)
  have heq := missingEnds_sum ω Z S
  rw [mul_assoc] at heq
  omega

open scoped Classical in
/-- Otherwise the untoppled nonroots have no open neighbour elsewhere in
`Z`. Their missing ends along the coordinate axes pay for at least `d` grains. -/
theorem loss_at_toppled_root (ha : ω ∈ inducedAttachment r S)
    (hr : r ∉ Z) (hA : (S ∩ Z).Nonempty) :
    2 * d ≤ ∑ x ∈ S ∩ Z, missingEnds ω Z x := by
  let A := S ∩ Z
  have hdeg : (∑ x ∈ A, openDegreeOn ω Z x) ≤
      ∑ x ∈ A, (A.filter (neighbor x)).card := by
    refine Finset.sum_le_sum fun x hx => Finset.card_le_card ?_
    intro y hy
    obtain ⟨hyZ, hxy⟩ := Finset.mem_filter.mp hy
    have hyS := (attachment_bond_mem ha (Finset.mem_inter.mp hx).1 hxy).resolve_right
      (fun he => hr (he ▸ hyZ))
    exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hyS, hyZ⟩, bondAdj_neighbor hxy⟩
  have h := (Nat.add_le_add_right hdeg (2 * d)).trans (lattice_degree_sum_le hA)
  have heq := missingEnds_sum ω Z A
  change 2 * d ≤ ∑ x ∈ A, missingEnds ω Z x
  omega

open scoped Classical in
/-- The attachment contributes a loss only if some vertex has not toppled. -/
theorem loss_on_attachment (hd : 2 ≤ d) (ha : ω ∈ inducedAttachment r S)
    (hshape : lossShape r S L) (hroot : r ∈ Z → S ⊆ Z) :
    2 * (if Disjoint (insert r S) Z then 0 else L) ≤ ∑ x ∈ S ∩ Z, missingEnds ω Z x := by
  split_ifs with h
  · simp
  by_cases hr : r ∈ Z
  · exact loss_at_untoppled_root hd ha hshape (hroot hr)
  obtain ⟨x, hx, hxZ⟩ := Finset.not_disjoint_iff.mp h
  have hxS := (Finset.mem_insert.mp hx).resolve_left (fun he => hr (he ▸ hxZ))
  exact (Nat.mul_le_mul_left 2 (hshape.2.1.trans hd)).trans
    (loss_at_toppled_root ha hr ⟨x, Finset.mem_inter.mpr ⟨hxS, hxZ⟩⟩)

variable {ι : Type*} {I : Finset ι} {root : ι → Vertex d}
    {sites : ι → Finset (Vertex d)} {loss : ι → ℕ}

open scoped Classical in
/-- The nonroots of different attachments are disjoint, so lost excesses
can use each untoppled vertex at most once. -/
theorem attachment_loss_budget (hd : 2 ≤ d)
    (ha : ∀ i ∈ I, ω ∈ inducedAttachment (root i) (sites i))
    (hshape : ∀ i ∈ I, lossShape (root i) (sites i) (loss i))
    (hroot : ∀ i ∈ I, root i ∈ Z → sites i ⊆ Z)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (sites i) (sites j)) :
    openEdgesOn ω Z + (∑ i ∈ I, if Disjoint (insert (root i) (sites i)) Z then 0 else loss i)
      ≤ d * Z.card := by
  let A (i : ι) := sites i ∩ Z
  have hp : (I : Set ι).PairwiseDisjoint A := by
    intro i hi j hj hij
    exact (hdisj i hi j hj hij).mono (Finset.inter_subset_left) (Finset.inter_subset_left)
  have hsub : I.biUnion A ⊆ Z := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp hi).2
  have hsum : 2 * (∑ i ∈ I, if Disjoint (insert (root i) (sites i)) Z then 0 else loss i) ≤
      ∑ x ∈ Z, missingEnds ω Z x := by
    rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
    rw [Finset.sum_biUnion hp]
    exact Finset.sum_le_sum fun i hi => loss_on_attachment hd (ha i hi) (hshape i hi) (hroot i hi)
  have heq := missingEnds_sum ω Z Z
  rw [openDegreeOn_sum, mul_assoc] at heq
  omega

end Sandpile.Density.Shell

end

end Papers.sandpile_density
