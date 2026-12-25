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
# Counting edges and excesses on the toppled set

Assign each edge to the endpoint whose last toppling occurred first.
On a wholly toppled attachment the earliest such toppling is at the
root. Otherwise all neighbours of the earliest site would return a grain,
contradicting stability. Hence its nonroots pay exactly for their internal
edges and their excesses can be summed on disjoint sets.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

open Finset

variable {d : ℕ} {ω : Bond d → Bool} {U Z S : Finset (Vertex d)} {r : Vertex d}
    {H F last : Vertex d → ℕ} {ι : Type*}

open scoped Classical in
private theorem adj_ne {x y : Vertex d} (ha : bondAdj ω x y) : x ≠ y := by
  obtain ⟨i, hi, _⟩ := bondAdj_neighbor ha
  rintro rfl
  simp at hi

open scoped Classical in
/-- Count the neighbours in A that toppled later than x. -/
noncomputable def laterDegree (ω : Bond d → Bool) (A : Finset (Vertex d))
    (last : Vertex d → ℕ) (x : Vertex d) : ℕ :=
  openDegreeOn ω (A.filter (fun y => last x < last y)) x

open scoped Classical in
theorem laterDegree_sum (ω : Bond d → Bool) (A : Finset (Vertex d))
    (last : Vertex d → ℕ) (hinj : Set.InjOn last (↑A : Set (Vertex d))) :
    ∑ x ∈ A, laterDegree ω A last x = openEdgesOn ω A := by
  let c (x y : Vertex d) : ℕ := if last x < last y ∧ bondAdj ω x y then 1 else 0
  have hc (x : Vertex d) : laterDegree ω A last x = ∑ y ∈ A, c x y := by
    simp only [laterDegree, openDegreeOn, filter_filter, card_filter, c]
  have hpair (x : Vertex d) (hx : x ∈ A) (y : Vertex d) (hy : y ∈ A) :
      c x y + c y x = if bondAdj ω x y then 1 else 0 := by
    have hsymm : bondAdj ω y x ↔ bondAdj ω x y := ⟨bondAdj_symm, bondAdj_symm⟩
    by_cases h : bondAdj ω x y
    · have hne : last x ≠ last y := fun he => adj_ne h (hinj hx hy he)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [c, hsymm, h, hlt, hlt.not_gt]
      · simp [c, hsymm, h, hgt, hgt.not_gt]
    · simp [c, hsymm, h]
  have hsum : (∑ x ∈ A, laterDegree ω A last x) + (∑ x ∈ A, laterDegree ω A last x) =
      ∑ x ∈ A, openDegreeOn ω A x := by
    simp_rw [hc]
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_add_distrib, openDegreeOn, card_filter]
    exact sum_congr rfl (fun y hy => hpair x hx y hy)
  rw [openDegreeOn_sum] at hsum
  omega

open scoped Classical in
private theorem root_earliest (hrun : RunData ω U Z H F last)
    (ha : ω ∈ inducedAttachment r S) (hsub : insert r S ⊆ U \ Z) :
    ∀ x ∈ S, last r < last x := by
  obtain ⟨w, hw, hmin⟩ := exists_min_image (insert r S) last (insert_nonempty r S)
  have hwA := hsub hw
  have hwS : w ∉ S := by
    intro hm
    have inside (y : Vertex d) (hy : bondAdj ω w y) : y ∈ insert r S :=
      mem_insert.mpr (attachment_bond_mem ha hm hy).symm
    have hstable := hrun.stable w (mem_sdiff.mp hwA).1
      (fun y hy => (mem_sdiff.mp (hsub (inside y hy))).1)
    have hdeg : openDegreeOn ω U w ≤
        openDegreeOn ω ((U \ Z).filter (fun y => last w < last y)) w := by
      apply card_le_card
      intro y hy
      obtain ⟨_, hadj⟩ := mem_filter.mp hy
      have hyI := inside y hadj
      have hyA := hsub hyI
      have hne : last w ≠ last y :=
        fun he => adj_ne hadj (hrun.ordered hwA hyA he)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hyA, lt_of_le_of_ne (hmin y hyI) hne⟩, hadj⟩
    exact hstable.not_ge (hdeg.trans (hrun.paid w hwA))
  have wr : w = r := (mem_insert.mp hw).resolve_right hwS
  subst w
  intro x hx
  have hxI : x ∈ insert r S := mem_insert_of_mem hx
  exact lt_of_le_of_ne (hmin x hxI) fun he => hwS ((hrun.ordered hwA (hsub hxI) he).symm ▸ hx)

open scoped Classical in
theorem laterDegree_nonroots (hrun : RunData ω U Z H F last)
    (ha : ω ∈ inducedAttachment r S) (hsub : insert r S ⊆ U \ Z) :
    ∑ x ∈ S, laterDegree ω (U \ Z) last x = openEdgesOn ω S := by
  have hS := (subset_insert r S).trans hsub
  rw [← laterDegree_sum ω S last (hrun.ordered.mono hS)]
  refine sum_congr rfl fun x hx => ?_
  unfold laterDegree openDegreeOn
  congr 1
  ext y
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨_, hlt⟩, hxy⟩
    refine ⟨⟨?_, hlt⟩, hxy⟩
    rcases attachment_bond_mem ha hx hxy with hy | rfl
    · exact hy
    · exact False.elim ((root_earliest hrun ha hsub x hx).not_gt hlt)
  · rintro ⟨⟨hy, hlt⟩, hxy⟩
    exact ⟨⟨hS hy, hlt⟩, hxy⟩

open scoped Classical in
/-- Add disjoint block improvements to a pointwise bound on a finite set. -/
theorem sum_disjoint_improvements {X : Type*} (A : Finset X)
    (I : Finset ι) (sites : ι → Finset X) (cost : ι → ℕ) (f g : X → ℕ)
    (hsub : ∀ i ∈ I, sites i ⊆ A)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (sites i) (sites j))
    (hfg : ∀ x ∈ A, f x ≤ g x)
    (himprove : ∀ i ∈ I, (∑ x ∈ sites i, f x) + cost i ≤ ∑ x ∈ sites i, g x) :
    (∑ x ∈ A, f x) + (∑ i ∈ I, cost i) ≤ ∑ x ∈ A, g x := by
  classical
  have hsub' : I.biUnion sites ⊆ A := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact hsub i hi hxi
  have hp : (↑I : Set ι).PairwiseDisjoint sites :=
    fun i hi j hj hij => hdisj i hi j hj hij
  have hpart : (∑ x ∈ I.biUnion sites, f x) + (∑ i ∈ I, cost i) ≤
      ∑ x ∈ I.biUnion sites, g x := by
    rw [sum_biUnion hp, sum_biUnion hp, ← sum_add_distrib]
    exact sum_le_sum himprove
  have hrest : ∑ x ∈ A \ I.biUnion sites, f x ≤ ∑ x ∈ A \ I.biUnion sites, g x :=
    sum_le_sum fun x hx => hfg x (mem_sdiff.mp hx).1
  rw [← sum_sdiff hsub', ← sum_sdiff hsub' (f := g), Nat.add_assoc]
  exact Nat.add_le_add hrest hpart

open scoped Classical in
theorem all_toppled_bound {I : Finset ι} {root : ι → Vertex d}
    {sites : ι → Finset (Vertex d)} {loss : ι → ℕ}
    (hrun : RunData ω U Z H F last)
    (ha : ∀ i ∈ I, ω ∈ inducedAttachment (root i) (sites i))
    (hsub : ∀ i ∈ I, insert (root i) (sites i) ⊆ U)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (sites i) (sites j))
    (hgain : ∀ i ∈ I, Disjoint (insert (root i) (sites i)) Z →
      openEdgesOn ω (sites i) + loss i ≤ ∑ x ∈ sites i, H x) :
    openEdgesOn ω (U \ Z) +
      (∑ i ∈ I, if Disjoint (insert (root i) (sites i)) Z then loss i else 0)
          ≤ ∑ x ∈ U \ Z, H x := by
  have hfull (i : ι) (hi : i ∈ I.filter (fun j => Disjoint (insert (root j) (sites j)) Z)) :
      insert (root i) (sites i) ⊆ U \ Z := by
    obtain ⟨hiI, hdis⟩ := mem_filter.mp hi
    exact fun x hx => mem_sdiff.mpr ⟨hsub i hiI hx, disjoint_left.mp hdis hx⟩
  rw [← laterDegree_sum ω (U \ Z) last hrun.ordered, ← sum_filter]
  refine sum_disjoint_improvements _ _ sites loss _ _ ?_ ?_ hrun.paid ?_
  · exact fun i hi => (subset_insert _ _).trans (hfull i hi)
  · exact fun i hi j hj => hdisj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  · intro i hi
    obtain ⟨hiI, hdis⟩ := mem_filter.mp hi
    rw [laterDegree_nonroots hrun (ha i hiI) (hfull i hi)]
    exact hgain i hiI hdis

end Sandpile.Density.Shell

end

end Papers.sandpile_density
