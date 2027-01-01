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
-/

public import Papers.sandpile_density.Foundations.PercolationBasic

/-!
# Finite open-neighbor sets on `ℤ^d`

Direct construction of the finite set of open neighbors of a lattice site `x` in a bond
configuration `ω`, avoiding external graph-bridge dependencies.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace SandpileBall

variable {d : ℕ}

/-- The finite set of open neighbors of `x` in bond configuration `ω`. -/
def openNeighborFinset (ω : Config d) (x : Site d) : Finset (Site d) :=
  Finset.univ.biUnion fun i : Fin d =>
    (if ω (x, i) then {x + unitVec i} else ∅) ∪
      (if ω (x - unitVec i, i) then {x - unitVec i} else ∅)

/-- Membership in `openNeighborFinset ω x` is open adjacency to `x`. -/
theorem mem_openNeighborFinset {ω : Config d} {x y : Site d} :
    y ∈ openNeighborFinset ω x ↔ OpenAdj ω x y := by
  simp only [openNeighborFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, h | h⟩
    · split_ifs at h with hb
      · rw [Finset.mem_singleton] at h
        exact ⟨i, Or.inl ⟨h, hb⟩⟩
      · exact False.elim (Finset.notMem_empty _ h)
    · split_ifs at h with hb
      · rw [Finset.mem_singleton] at h
        subst y
        exact ⟨i, Or.inr ⟨(sub_add_cancel x (unitVec i)).symm, hb⟩⟩
      · exact False.elim (Finset.notMem_empty _ h)
  · rintro ⟨i, ⟨rfl, hb⟩ | ⟨hxy, hb⟩⟩
    · exact ⟨i, Or.inl (by simp [hb])⟩
    · have hy : y = x - unitVec i := eq_sub_of_add_eq hxy.symm
      subst y
      exact ⟨i, Or.inr (by simp [hb])⟩

private lemma add_unitVec_ne_sub_unitVec (x : Site d) (i j : Fin d) :
    x + unitVec i ≠ x - unitVec j := by
  intro h
  have hi := congrFun h i
  simp only [Pi.add_apply, Pi.sub_apply, unitVec, Pi.single_apply, ite_true] at hi
  split_ifs at hi <;> omega

private lemma add_unitVec_inj (x : Site d) {i j : Fin d}
    (h : x + unitVec i = x + unitVec j) : i = j := by
  by_contra hne
  have hi := congrFun h i
  simp [unitVec, Ne.symm hne] at hi

private lemma sub_unitVec_inj (x : Site d) {i j : Fin d}
    (h : x - unitVec i = x - unitVec j) : i = j := by
  by_contra hne
  have hi := congrFun h i
  simp [unitVec, Ne.symm hne] at hi

/-- Summing a function over `openNeighborFinset ω x` splits over the `2d` coordinate directions. -/
theorem sum_openNeighborFinset {M : Type*} [AddCommMonoid M] (ω : Config d) (x : Site d)
    (f : Site d → M) :
    ∑ y ∈ openNeighborFinset ω x, f y =
      ∑ i : Fin d,
        ((if ω (x, i) then f (x + unitVec i) else 0) +
          (if ω (x - unitVec i, i) then f (x - unitVec i) else 0)) := by
  let g (i : Fin d) : Finset (Site d) :=
    (if ω (x, i) then {x + unitVec i} else ∅) ∪
      (if ω (x - unitVec i, i) then {x - unitVec i} else ∅)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d)) : Set (Fin d)) g := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro y hyi hyj
    simp only [g, Finset.mem_union] at hyi hyj
    rcases hyi with hi | hi <;> rcases hyj with hj | hj
    · split_ifs at hi hj
      · rw [Finset.mem_singleton] at hi hj
        exact hij (add_unitVec_inj x (hi.symm.trans hj))
      all_goals simp at hi hj
    · split_ifs at hi hj
      · rw [Finset.mem_singleton] at hi hj
        exact add_unitVec_ne_sub_unitVec x i j (hi.symm.trans hj)
      all_goals simp at hi hj
    · split_ifs at hi hj
      · rw [Finset.mem_singleton] at hi hj
        exact add_unitVec_ne_sub_unitVec x j i (hj.symm.trans hi)
      all_goals simp at hi hj
    · split_ifs at hi hj
      · rw [Finset.mem_singleton] at hi hj
        exact hij (sub_unitVec_inj x (hi.symm.trans hj))
      all_goals simp at hi hj
  change ∑ y ∈ Finset.univ.biUnion g, f y = _
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : Disjoint (if ω (x, i) then ({x + unitVec i} : Finset (Site d)) else ∅)
      (if ω (x - unitVec i, i) then {x - unitVec i} else ∅) := by
    split_ifs
    · exact Finset.disjoint_singleton.mpr (add_unitVec_ne_sub_unitVec x i i)
    all_goals simp
  rw [Finset.sum_union hd]
  congr 1 <;> split_ifs <;> simp

end SandpileBall

end

end Papers.sandpile_density
