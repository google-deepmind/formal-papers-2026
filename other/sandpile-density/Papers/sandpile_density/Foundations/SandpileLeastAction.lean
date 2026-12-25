module

/-
Copyright (c) 2026 Ahmed Bou-Rabee, Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ahmed Bou-Rabee, Samuil Petkov
-/

/- Source paper attribution (adapted work):
Foundational lattice, bond percolation, ergodicity, and Abelian sandpile definitions
and lemmas adapted from Ahmed Bou-Rabee, "The sandpile on the supercritical percolation
cluster" (Apache-2.0),
https://github.com/nitromannitol/Sandpile-Percolation-Ball/tree/bdd562e88db5bf18f57a774aa02834962936cec7,
for the standalone formalization of Samuil Petkov, "Explicit Density Bounds for a
Single-Source Sandpile on the Infinite Percolation Cluster",
Hexagon 2612.02621v1 (2026), https://hexagonmath.org/2612.02621v1, CC BY 4.0.
-/

public import Papers.sandpile_density.Foundations.SandpileLegal

/-!
# The least action principle and uniqueness of the odometer function

The least action principle (`IsLegalSequence.firingCount_le`) bounds the number of topplings of
each vertex in a legal sequence by any `v` for which `η - laplacian ω v` is stable. It gives the
statement of Lemma 4.1 that the odometer function does not depend on the sequence of topplings
(`IsOdometer.unique`). The stabilization is nonnegative, stable, and has total mass `n`.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace SandpileBall

open Function

variable {d : ℕ} {ω : Config d}

/-- **Least action principle.** If `xs` is legal from `η` and `η - laplacian ω v` is stable on
the infinite cluster, then `xs` topples each vertex `x` at most `v x` times. -/
theorem IsLegalSequence.firingCount_le {η : Site d → ℤ} {xs : List (Site d)}
    (hxs : IsLegalSequence ω η xs) {v : Site d → ℕ}
    (hv : IsStable ω (η - laplacian ω fun x => (v x : ℤ))) : firingCount xs ≤ v := by
  induction xs generalizing η v with
  | nil => exact fun x => Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨⟨hxV, hdeg⟩, hrest⟩ := hxs
    -- The vertex `x` topples under `v`: otherwise it would stay unstable.
    have hvx : 1 ≤ v x := by
      by_contra h
      have hle : laplacian ω (fun y => (v y : ℤ)) x ≤ 0 :=
        laplacian_apply_nonpos (fun y => Nat.cast_nonneg _) (by rw [Nat.cast_eq_zero]; omega)
      have := hv x hxV
      rw [Pi.sub_apply] at this
      linarith
    -- Toppling `x` first and removing one toppling of `x` from `v` gives the same sandpile.
    let v' : Site d → ℕ := fun y => if y = x then v y - 1 else v y
    have hcast : (fun y => (v' y : ℤ)) =
        (fun y => (v y : ℤ)) - fun y => if y = x then 1 else 0 := by
      funext y
      by_cases hyx : y = x
      · subst hyx
        simp only [v', ite_true, Pi.sub_apply]
        rw [Nat.cast_sub hvx, Nat.cast_one]
      · simp only [v', ite_eq_right hyx, Pi.sub_apply, sub_zero]
    have hv' : IsStable ω (fire ω x η - laplacian ω fun y => (v' y : ℤ)) := by
      rw [hcast, laplacian_sub, fire]
      convert hv using 1
      abel
    intro y
    have hle := ih hrest hv' y
    rw [firingCount_cons, Pi.add_apply]
    by_cases hyx : y = x
    · subst hyx
      simp only [v', ite_true] at hle ⊢
      omega
    · simp only [v', ite_eq_right hyx] at hle ⊢
      omega

/-- The odometer function of the sandpile started from `n` grains at `o` is unique. -/
theorem IsOdometer.unique {d : ℕ} {ω : Config d} {o : Site d} {n : ℕ} {u u' : Site d → ℕ}
    (hu : IsOdometer ω o n u) (hu' : IsOdometer ω o n u') : u = u' := by
  obtain ⟨xs, hxs, hst, rfl⟩ := hu
  obtain ⟨xs', hxs', hst', rfl⟩ := hu'
  exact le_antisymm (hxs.firingCount_le hst') (hxs'.firingCount_le hst)

/-! ### Final heights -/

section Heights

variable {o : Site d} {n : ℕ} {u : Site d → ℕ}

/-- Applying `heights` to the toppling counts of `xs` gives the sandpile produced by `xs`. -/
theorem heights_firingCount (o : Site d) (n : ℕ) (xs : List (Site d)) :
    heights ω o n (firingCount xs) = finalConfig ω (pointMass o n) xs :=
  rfl

/-- The stabilization is nonnegative. -/
theorem IsOdometer.heights_nonneg (hu : IsOdometer ω o n u) (x : Site d) :
    0 ≤ heights ω o n u x := by
  obtain ⟨xs, hxs, -, rfl⟩ := hu
  exact hxs.finalConfig_nonneg (pointMass_nonneg o n) x

/-- The stabilization is stable on the infinite cluster. -/
theorem IsOdometer.isStable (hu : IsOdometer ω o n u) : IsStable ω (heights ω o n u) := by
  obtain ⟨xs, -, hst, rfl⟩ := hu
  exact hst

/-- At a vertex `x` of the infinite cluster, the stabilization is smaller than `degree ω x`. -/
theorem IsOdometer.heights_lt_degree (hu : IsOdometer ω o n u) {x : Site d}
    (hx : x ∈ infiniteCluster ω) : heights ω o n u x < degree ω x :=
  hu.isStable x hx

/-- The odometer function vanishes outside a finite set. -/
theorem IsOdometer.finite_support (hu : IsOdometer ω o n u) : {x | u x ≠ 0}.Finite := by
  obtain ⟨xs, -, -, rfl⟩ := hu
  refine Set.Finite.subset xs.toFinset.finite_toSet fun x hx => ?_
  rw [Set.mem_ofPred_eq, ne_eq, firingCount_eq_zero_iff, not_not] at hx
  exact List.mem_toFinset.2 hx

/-- The stabilization vanishes outside a finite set. -/
theorem IsOdometer.finite_support_heights (hu : IsOdometer ω o n u) :
    {x | heights ω o n u x ≠ 0}.Finite := by
  obtain ⟨xs, -, -, rfl⟩ := hu
  exact hasFiniteSupport_finalConfig (hasFiniteSupport_pointMass o n) xs

/-- Conservation of grains: the stabilization adds up to `n`. -/
theorem IsOdometer.finsum_heights (hu : IsOdometer ω o n u) : ∑ᶠ x, heights ω o n u x = n := by
  obtain ⟨xs, -, -, rfl⟩ := hu
  rw [heights_firingCount, finsum_finalConfig (hasFiniteSupport_pointMass o n),
    finsum_pointMass]

/-- The stabilization is at most `n` at every vertex. -/
theorem IsOdometer.heights_le (hu : IsOdometer ω o n u) (x : Site d) :
    heights ω o n u x ≤ n := by
  obtain ⟨xs, hxs, -, rfl⟩ := hu
  rw [← finsum_pointMass o n]
  exact hxs.finalConfig_le_finsum (pointMass_nonneg o n) (hasFiniteSupport_pointMass o n) x

end Heights

/-- The odometer function vanishes off `V`: only vertices of `V` topple. -/
theorem IsOdometer.eq_zero_of_notMem_infiniteCluster {ω : Config d} {o : Site d} {n : ℕ}
    {u : Site d → ℕ} (hu : IsOdometer ω o n u) {x : Site d}
    (hx : x ∉ infiniteCluster ω) : u x = 0 := by
  obtain ⟨xs, hxs, -, rfl⟩ := hu
  exact firingCount_eq_zero_iff.mpr fun h => hx (hxs.mem_infiniteCluster h)

/-- `-Δ u` vanishes off `V`, since `V` is closed under open neighbors. -/
theorem IsOdometer.laplacian_eq_zero_of_notMem {ω : Config d} {o : Site d} {n : ℕ}
    {u : Site d → ℕ} (hu : IsOdometer ω o n u) {x : Site d}
    (hx : x ∉ infiniteCluster ω) : laplacian ω (fun y => (u y : ℤ)) x = 0 := by
  have hux : u x = 0 := hu.eq_zero_of_notMem_infiniteCluster hx
  unfold laplacian
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : (if ω (x, i) then (u x : ℤ) - u (x + unitVec i) else 0) = 0 := by
    split_ifs with hb
    · have hxn : x + unitVec i ∉ infiniteCluster ω := fun hy =>
        hx (mem_infiniteCluster_of_openAdj hy ⟨i, Or.inr ⟨rfl, hb⟩⟩)
      simp [hux, hu.eq_zero_of_notMem_infiniteCluster hxn]
    · rfl
  have h2 : (if ω (x - unitVec i, i) then (u x : ℤ) - u (x - unitVec i) else 0) = 0 := by
    split_ifs with hb
    · have hxn : x - unitVec i ∉ infiniteCluster ω := fun hy =>
        hx (mem_infiniteCluster_of_openAdj hy ⟨i, Or.inl ⟨(sub_add_cancel x (unitVec i)).symm, hb⟩⟩)
      simp [hux, hu.eq_zero_of_notMem_infiniteCluster hxn]
    · rfl
  rw [h1, h2, add_zero]

/-- If `o ∈ V`, the stabilization vanishes off `V`. -/
theorem IsOdometer.heights_eq_zero_of_notMem {ω : Config d} {o : Site d} {n : ℕ}
    {u : Site d → ℕ} (hu : IsOdometer ω o n u) (ho : o ∈ infiniteCluster ω) {x : Site d}
    (hx : x ∉ infiniteCluster ω) : heights ω o n u x = 0 := by
  rw [heights, Pi.sub_apply, pointMass_apply_of_ne fun (h : x = o) => hx (h ▸ ho),
    hu.laplacian_eq_zero_of_notMem hx, sub_zero]

/-- If `o ∈ V`, the vertices with nonzero stabilization lie in `V`. -/
theorem IsOdometer.mem_infiniteCluster_of_heights_ne_zero {ω : Config d} {o : Site d} {n : ℕ}
    {u : Site d → ℕ} (hu : IsOdometer ω o n u) (ho : o ∈ infiniteCluster ω) {x : Site d}
    (hx : heights ω o n u x ≠ 0) : x ∈ infiniteCluster ω := by
  by_contra h
  exact hx (hu.heights_eq_zero_of_notMem ho h)

/-- There is a finite subset of the infinite cluster containing `o` outside of which `heights`
vanishes. -/
theorem IsOdometer.exists_finset_heights {ω : Config d} {o : Site d} {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer ω o n u) (ho : o ∈ infiniteCluster ω) :
    ∃ S : Finset (Site d), (S : Set (Site d)) ⊆ infiniteCluster ω ∧ o ∈ S ∧
      ∀ y ∉ S, heights ω o n u y = 0 := by
  classical
  refine ⟨insert o hu.finite_support_heights.toFinset, fun y hy => ?_,
    Finset.mem_insert_self _ _, fun y hy => ?_⟩
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ho
    · exact hu.mem_infiniteCluster_of_heights_ne_zero ho
        ((Set.Finite.mem_toFinset _).1 hy)
  · by_contra h
    exact hy (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 h))

end SandpileBall

end

end Papers.sandpile_density
