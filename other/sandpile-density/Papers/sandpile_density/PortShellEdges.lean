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

public import Papers.sandpile_density.PortClusterDegree

/-!
# Degree sums in a finite lattice region

Every open bond inside a finite set contributes one to the degree of
each endpoint. A bond leaving the set contributes to neither degree.
Opening all bonds recovers the degree sum on a rooted lattice shape.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell

variable {d : ℕ}


open scoped Classical in
/-- Two sites are adjacent in the bond configuration if their common bond is open. -/
def bondAdj (ω : Bond d → Bool) (x y : Vertex d) : Prop :=
  ∃ e : Bond d, e.val = s(x, y) ∧ ω e = true

open scoped Classical in
/-- Number of open neighbours of `x` that belong to `A`. -/
noncomputable def openDegreeOn (ω : Bond d → Bool) (A : Finset (Vertex d)) (x : Vertex d) : ℕ :=
  (A.filter (bondAdj ω x)).card

open scoped Classical in
/-- Number of unordered open bonds with both ends in `A`. -/
noncomputable def openEdgesOn (ω : Bond d → Bool) (A : Finset (Vertex d)) : ℕ :=
  {e : Bond d | (∀ z ∈ e.val, z ∈ A) ∧ ω e = true}.ncard

open scoped Classical in
theorem bondAdj_neighbor {ω : Bond d → Bool} {x y : Vertex d} (h : bondAdj ω x y) :
    neighbor x y := by
  obtain ⟨e, he, _⟩ := h
  obtain ⟨a, b, he', ha⟩ := e.property
  rcases Sym2.eq_iff.mp (he'.symm.trans he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ha
  · obtain ⟨i, hi, hh⟩ := ha
    exact ⟨i, by omega, fun j hj => (hh j hj).symm⟩

open scoped Classical in
theorem bondAdj_symm {ω : Bond d → Bool} {x y : Vertex d} (h : bondAdj ω x y) :
    bondAdj ω y x := by
  obtain ⟨e, he, ho⟩ := h
  exact ⟨e, he.trans Sym2.eq_swap, ho⟩

open scoped Classical in
theorem openBondsOn_finite (ω : Bond d → Bool) (A : Finset (Vertex d)) :
    {e : Bond d | (∀ z ∈ e.val, z ∈ A) ∧ ω e = true}.Finite := by
  apply Set.Finite.of_finite_image (f := fun e : Bond d => e.val) _ (Subtype.val_injective.injOn)
  apply (((A.finite_toSet).prod (A.finite_toSet)).image
      (fun z : Vertex d × Vertex d => s(z.1, z.2))).subset
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨x, y, h, _⟩ := e.property
  refine ⟨(x, y), ⟨he.1 x ?_, he.1 y ?_⟩, h.symm⟩
  · rw [h]; exact Sym2.mem_mk_left _ _
  · rw [h]; exact Sym2.mem_mk_right _ _

open scoped Classical in
/-- The other endpoint identifies each incident open bond uniquely. -/
theorem openDegreeOn_eq_ncard (ω : Bond d → Bool) {A : Finset (Vertex d)}
    {r : Vertex d} (hr : r ∈ A) :
    openDegreeOn ω A r =
      {e : Bond d | ((∀ z ∈ e.val, z ∈ A) ∧ ω e = true) ∧ r ∈ e.val}.ncard := by
  unfold openDegreeOn
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr
    (fun z hz => (⟨s(r, z), r, z, rfl, bondAdj_neighbor (Finset.mem_filter.mp hz).2⟩ : Bond d))
    ?_ ?_ ?_
  · intro z hz
    refine ⟨⟨?_, ?_⟩, Sym2.mem_mk_left _ _⟩
    · intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hr
      · exact (Finset.mem_filter.mp hz).1
    · obtain ⟨e, he, ho⟩ := (Finset.mem_filter.mp hz).2
      exact (congrArg ω (Subtype.ext he)).symm.trans ho
  · intro x y _ _ h
    have e : s(r, x) = s(r, y) := congrArg (fun e : Bond d => e.val) h
    rcases Sym2.eq_iff.mp e with ⟨_, hxy⟩ | ⟨hy, hx⟩
    · exact hxy
    · exact hx.trans hy
  · rintro e ⟨⟨he, ho⟩, h⟩
    obtain ⟨u, v, huv, _⟩ := e.property
    rw [huv] at h
    rcases Sym2.mem_iff.mp h with rfl | rfl
    · have hq : v ∈ A := he v (by rw [huv]; exact Sym2.mem_mk_right _ _)
      exact ⟨v, Finset.mem_filter.mpr ⟨hq, e, huv, ho⟩, Subtype.ext huv.symm⟩
    · have hq : u ∈ A := he u (by rw [huv]; exact Sym2.mem_mk_left _ _)
      have hvu : e.val = s(r, u) := huv.trans Sym2.eq_swap
      exact ⟨u, Finset.mem_filter.mpr ⟨hq, e, hvu, ho⟩, Subtype.ext hvu.symm⟩

open scoped Classical in
/-- Each open bond has two distinct endpoints, including in dimension one. -/
theorem openDegreeOn_sum (ω : Bond d → Bool) (A : Finset (Vertex d)) :
    ∑ x ∈ A, openDegreeOn ω A x = 2 * openEdgesOn ω A := by
  let O := (openBondsOn_finite ω A).toFinset
  have hO (e : Bond d) : e ∈ O ↔ (∀ z ∈ e.val, z ∈ A) ∧ ω e = true :=
    Set.Finite.mem_toFinset _
  have hpair (e : Bond d) (he : e ∈ O) :
      ∑ z ∈ A, (if z ∈ e.val then 1 else 0 : ℕ) = 2 := by
    have hm := ((hO e).mp he).1
    obtain ⟨x, y, h, i, hi, _⟩ := e.property
    have hne : x ≠ y := by rintro rfl; simp at hi
    have hfilter : A.filter (fun z => z ∈ e.val) = {x, y} := by
      ext z
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hz => Sym2.mem_iff.mp (h ▸ hz.2 : z ∈ s(x, y)), fun hz => by
        have hmem : z ∈ e.val := by rw [h]; exact Sym2.mem_iff.mpr hz
        exact ⟨hm z hmem, hmem⟩⟩
    rw [← Finset.card_filter, hfilter]
    simp [hne]
  have hdeg (z : Vertex d) (hz : z ∈ A) :
      openDegreeOn ω A z = ∑ e ∈ O, (if z ∈ e.val then 1 else 0 : ℕ) := by
    have heq : {e : Bond d | ((∀ x ∈ e.val, x ∈ A) ∧ ω e = true) ∧ z ∈ e.val} =
        ↑(O.filter (fun e => z ∈ e.val)) := by
      ext e
      simp only [Finset.mem_coe, Finset.mem_filter, hO, Set.mem_ofPred_eq]
    rw [openDegreeOn_eq_ncard ω hz, heq, Set.ncard_coe_finset, Finset.card_filter]
  unfold openEdgesOn
  rw [Set.ncard_eq_toFinset_card _ (openBondsOn_finite ω A), Finset.sum_congr rfl hdeg,
    Finset.sum_comm, Finset.sum_const_nat hpair, Nat.mul_comm]

open scoped Classical in
/-- Count a bond across two vertex classes from either endpoint. -/
theorem openDegreeOn_sum_comm (ω : Bond d → Bool) (A B : Finset (Vertex d)) :
    ∑ x ∈ A, openDegreeOn ω B x = ∑ y ∈ B, openDegreeOn ω A y := by
  simp only [openDegreeOn, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [show bondAdj ω x y ↔ bondAdj ω y x from ⟨bondAdj_symm, bondAdj_symm⟩]

open scoped Classical in
/-- Split the edge count across two disjoint regions. Each crossing bond is
counted at its endpoint in the second region. -/
theorem openEdgesOn_union {A B : Finset (Vertex d)} (ω : Bond d → Bool) (hd : Disjoint A B) :
    openEdgesOn ω (A ∪ B) = openEdgesOn ω A + openEdgesOn ω B +
      ∑ x ∈ B, openDegreeOn ω A x := by
  have hdeg (x : Vertex d) :
      openDegreeOn ω (A ∪ B) x = openDegreeOn ω A x + openDegreeOn ω B x := by
    unfold openDegreeOn
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum := openDegreeOn_sum ω (A ∪ B)
  rw [Finset.sum_union hd] at hsum
  simp only [hdeg, Finset.sum_add_distrib, openDegreeOn_sum, openDegreeOn_sum_comm ω A B] at hsum
  omega

open scoped Classical in
/-- In a region `U` with untoppled set `Z`, deleting the untoppled sites
removes precisely the internal bonds of `Z` and the crossing bonds. -/
theorem openEdgesOn_partition {U Z : Finset (Vertex d)} (ω : Bond d → Bool) (hz : Z ⊆ U) :
    openEdgesOn ω U = openEdgesOn ω (U \ Z) + openEdgesOn ω Z +
      ∑ x ∈ Z, openDegreeOn ω (U \ Z) x := by
  have hdis : Disjoint (U \ Z) Z :=
    Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2
  have h := openEdgesOn_union ω hdis
  rwa [Finset.sdiff_union_of_subset hz] at h

open scoped Classical in
/-- With every lattice bond open, the finite-region degree sum specializes
to the internal edge count of the rooted shape. -/
theorem lattice_degree_sum_eq (r : Vertex d) (S : Finset (Vertex d)) (_hr : r ∉ S) :
    (∑ x ∈ insert r S, ((insert r S).filter (neighbor x)).card) =
      2 * (internal r S).ncard := by
  have hadj : bondAdj (fun _ : Bond d => true) = neighbor := by
    funext x y
    exact propext ⟨bondAdj_neighbor, fun h => ⟨⟨s(x, y), x, y, rfl, h⟩, rfl, rfl⟩⟩
  have heq : {e : Bond d | (∀ z ∈ e.val, z ∈ insert r S) ∧ true = true} = internal r S := by
    ext e
    simp only [Set.mem_ofPred_eq, internal, Finset.mem_insert, and_true]
    grind
  have h := openDegreeOn_sum (fun _ => true) (insert r S)
  unfold openDegreeOn openEdgesOn at h
  rw [hadj, heq] at h
  exact h

end Sandpile.Density.Shell

end

end Papers.sandpile_density
