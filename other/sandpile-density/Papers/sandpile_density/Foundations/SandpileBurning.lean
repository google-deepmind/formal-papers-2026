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

public import Papers.sandpile_density.Foundations.SandpileLeastAction

/-!
# The burning bound

Consider a sequence of legal topplings started from `n` grains at `o`, and let `F` be the set of
vertices that topple. The resulting sandpile has no forbidden subconfiguration in `F`
(`IsLegalSequence.isBurnable`), so for every finite `E ⊆ F` its sum over `E` is at least the number
of open bonds with both ends in `E`, which is (3.1) (`IsBurnable.sum_degreeIn_le`). A vertex of `F`
other than `o` has an open neighbor that toppled before it, so `F` lies in the open cluster of `o`
and has at least `#F - 1` open bonds inside it. Hence at most `n + 1` vertices topple
(`IsLegalSequence.card_toFinset_le`), and all grains stay in the box of radius `n + 1` around `o`
(`IsLegalSequence.abs_sub_le_of_finalConfig_ne_zero`). The last section applies these results to
odometer functions.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace SandpileBall

open Function

variable {d : ℕ} {ω : Config d}

/-- Adjacency in the open graph is symmetric. -/
theorem openAdj_comm {x y : Site d} : OpenAdj ω x y ↔ OpenAdj ω y x :=
  ⟨OpenAdj.symm, OpenAdj.symm⟩

/-- Open neighbors differ by at most one in each coordinate. -/
theorem abs_sub_le_one_of_openAdj {x y : Site d} (h : OpenAdj ω x y) (i : Fin d) :
    |x i - y i| ≤ 1 := by
  have key : ∀ j : Fin d, |unitVec j i| ≤ 1 := fun j => by
    rw [unitVec, Pi.single_apply]
    split_ifs <;> simp
  obtain ⟨j, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ := h
  · rw [Pi.add_apply, sub_add_cancel_left, abs_neg]
    exact key j
  · rw [Pi.add_apply, add_sub_cancel_left]
    exact key j

/-! ### Degrees inside a finite set -/

section DegreeIn

open scoped Classical in
/-- The number of open neighbors of `x` lying in the finite set `E`. -/
noncomputable def degreeIn (ω : Config d) (E : Finset (Site d)) (x : Site d) : ℕ :=
  (E.filter (OpenAdj ω x)).card

variable {E : Finset (Site d)} {x y z : Site d}

/-- `degreeIn ω E x` is the number of open neighbors of `x` in `E`. -/
theorem degreeIn_eq_card_filter [DecidablePred (OpenAdj ω x)] :
    degreeIn ω E x = (E.filter (OpenAdj ω x)).card := by
  unfold degreeIn
  convert rfl

/-- No vertex has open neighbors in the empty set. -/
@[simp]
theorem degreeIn_empty : degreeIn ω ∅ x = 0 := by
  classical
  simp [degreeIn_eq_card_filter]

/-- The number of open neighbors in `E` is monotone in `E`. -/
theorem degreeIn_mono {E' : Finset (Site d)} (h : E ⊆ E') : degreeIn ω E x ≤ degreeIn ω E' x := by
  classical
  simp only [degreeIn_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- A vertex with an open neighbor in `E` has at least one open neighbor in `E`. -/
theorem one_le_degreeIn (hy : y ∈ E) (h : OpenAdj ω x y) : 1 ≤ degreeIn ω E x := by
  classical
  rw [degreeIn_eq_card_filter]
  exact Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hy, h⟩⟩

/-- Removing a vertex from `E` removes at most one open neighbor of `z`. -/
theorem degreeIn_le_degreeIn_erase_add_one (E : Finset (Site d)) (x z : Site d) :
    degreeIn ω E z ≤ degreeIn ω (E.erase x) z + 1 := by
  classical
  simp only [degreeIn_eq_card_filter, Finset.filter_erase]
  have := Finset.pred_card_le_card_erase (s := E.filter (OpenAdj ω z)) (a := x)
  omega

/-- Removing from `E` a vertex that is not adjacent to `z` does not change the open neighbors
of `z` in `E`. -/
theorem degreeIn_erase_of_not_openAdj (h : ¬ OpenAdj ω z x) :
    degreeIn ω (E.erase x) z = degreeIn ω E z := by
  classical
  simp only [degreeIn_eq_card_filter, Finset.filter_erase]
  rw [Finset.erase_eq_of_notMem fun hx => h (Finset.mem_filter.1 hx).2]

/-- Adding `x` to `E` does not change the number of open neighbors of `x` in `E`. -/
theorem degreeIn_insert_self : degreeIn ω (insert x E) x = degreeIn ω E x := by
  classical
  simp only [degreeIn_eq_card_filter, Finset.filter_insert]
  rw [ite_eq_right fun h : OpenAdj ω x x => h.ne rfl]

/-- Adding to `E` a new open neighbor of `y` adds one open neighbor of `y`. -/
theorem degreeIn_insert_of_openAdj (hx : x ∉ E) (h : OpenAdj ω y x) :
    degreeIn ω (insert x E) y = degreeIn ω E y + 1 := by
  classical
  simp only [degreeIn_eq_card_filter, Finset.filter_insert]
  rw [ite_eq_left h, Finset.card_insert_of_notMem fun hx' => hx (Finset.mem_filter.1 hx').1]

/-- Adding to `E` a vertex that is not adjacent to `y` does not change the open neighbors
of `y` in `E`. -/
theorem degreeIn_insert_of_not_openAdj (h : ¬ OpenAdj ω y x) :
    degreeIn ω (insert x E) y = degreeIn ω E y := by
  classical
  simp only [degreeIn_eq_card_filter, Finset.filter_insert]
  rw [ite_eq_right h]

/-- Adding a new vertex `x` to `E` adds `2 * degreeIn ω E x` to the sum of the degrees inside
the set, which is twice the number of open bonds inside the set. -/
theorem sum_degreeIn_insert (hx : x ∉ E) :
    ∑ y ∈ insert x E, degreeIn ω (insert x E) y =
      ∑ y ∈ E, degreeIn ω E y + 2 * degreeIn ω E x := by
  classical
  have h : ∀ y ∈ E, degreeIn ω (insert x E) y =
      degreeIn ω E y + if OpenAdj ω y x then 1 else 0 := by
    intro y _
    split_ifs with hyx
    · exact degreeIn_insert_of_openAdj hx hyx
    · rw [degreeIn_insert_of_not_openAdj hyx, add_zero]
  have hsymm : (E.filter fun y => OpenAdj ω y x).card = degreeIn ω E x := by
    rw [degreeIn_eq_card_filter]
    exact congrArg Finset.card (Finset.filter_congr fun y _ => openAdj_comm)
  rw [Finset.sum_insert hx, degreeIn_insert_self, Finset.sum_congr rfl h, Finset.sum_add_distrib,
    ← Finset.card_filter, hsymm]
  ring

end DegreeIn

/-! ### Sandpiles without forbidden subconfigurations -/

section Burnable

/-- `IsBurnable ω η F` says that `η` has no forbidden subconfiguration in `F`: every nonempty
finite subset `E` of `F` contains a vertex `x` with at least as many grains as open neighbors
in `E`. -/
def IsBurnable (ω : Config d) (η : Site d → ℤ) (F : Set (Site d)) : Prop :=
  ∀ E : Finset (Site d), E.Nonempty → (E : Set (Site d)) ⊆ F →
    ∃ x ∈ E, (degreeIn ω E x : ℤ) ≤ η x

variable {η : Site d → ℤ} {F : Set (Site d)} {x : Site d}

/-- Every sandpile is burnable on the empty set. -/
theorem isBurnable_empty (η : Site d → ℤ) : IsBurnable ω η ∅ := fun E hE hEF => by
  obtain ⟨y, hy⟩ := hE
  exact absurd (hEF hy) (Set.notMem_empty y)

/-- A sandpile burnable on `F` is burnable on every subset of `F`. -/
theorem IsBurnable.mono {F' : Set (Site d)} (h : IsBurnable ω η F) (hF : F' ⊆ F) :
    IsBurnable ω η F' :=
  fun E hE hEF => h E hE (hEF.trans hF)

/-- A legal toppling at `x` keeps the sandpile burnable on the set of toppled vertices, with `x`
added to it. -/
theorem IsBurnable.fire (h : IsBurnable ω η F) (hx : CanFire ω η x) :
    IsBurnable ω (fire ω x η) (insert x F) := by
  intro E hE hEF
  by_cases hne : (E.erase x).Nonempty
  · -- A vertex of `E.erase x` as in the definition before the toppling works for `E` after it.
    have hsub : ((E.erase x : Finset (Site d)) : Set (Site d)) ⊆ F := by
      intro y hy
      rw [Finset.coe_erase] at hy
      rcases hEF hy.1 with rfl | hyF
      · exact absurd rfl hy.2
      · exact hyF
    obtain ⟨z, hz, hzle⟩ := h _ hne hsub
    refine ⟨z, Finset.mem_of_mem_erase hz, ?_⟩
    by_cases hadj : OpenAdj ω z x
    · have h₁ : (degreeIn ω E z : ℤ) ≤ degreeIn ω (E.erase x) z + 1 := by
        exact_mod_cast degreeIn_le_degreeIn_erase_add_one E x z
      have h₂ := add_one_le_fire_apply η hadj
      linarith
    · rw [← degreeIn_erase_of_not_openAdj hadj]
      exact hzle.trans (le_fire_apply η (Finset.ne_of_mem_erase hz))
  · -- Otherwise `E = {x}`, and `x` keeps a nonnegative number of grains.
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨y, hy⟩ := hE
    have hxE : x ∈ E := by
      by_contra hxE
      rw [Finset.erase_eq_of_notMem hxE] at hne
      rw [hne] at hy
      exact Finset.notMem_empty y hy
    refine ⟨x, hxE, ?_⟩
    rw [← degreeIn_erase_of_not_openAdj fun h => h.ne rfl, hne, degreeIn_empty, fire_apply_self]
    have := hx.2
    push_cast
    linarith

/-- The sandpile after a legal sequence is burnable on the set of toppled vertices. -/
theorem IsLegalSequence.isBurnable {xs : List (Site d)} (h : IsLegalSequence ω η xs) :
    IsBurnable ω (finalConfig ω η xs) (xs.toFinset : Set (Site d)) := by
  have := h.invariant (P := fun η F => IsBurnable ω η (F : Set (Site d)))
    (fun _ _ _ hη hx => by rw [Finset.coe_insert]; exact hη.fire hx) (F := ∅)
    (by rw [Finset.coe_empty]; exact isBurnable_empty η)
  rwa [Finset.empty_union] at this

/-- If `η` is burnable on `F`, then for every finite `E ⊆ F` the number of open bonds with both
ends in `E` is at most the number of grains on `E`. -/
theorem IsBurnable.sum_degreeIn_le (h : IsBurnable ω η F) {E : Finset (Site d)}
    (hE : (E : Set (Site d)) ⊆ F) : ∑ x ∈ E, (degreeIn ω E x : ℤ) ≤ 2 * ∑ x ∈ E, η x := by
  induction E using Finset.strongInduction with
  | H E ih =>
    rcases E.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨x, hx, hxle⟩ := h E hne hE
    have hE' : E.erase x ⊂ E := Finset.erase_ssubset hx
    have ih' := ih _ hE' ((Finset.coe_subset.2 hE'.subset).trans hE)
    have hdeg : (degreeIn ω (E.erase x) x : ℤ) ≤ degreeIn ω E x := by
      exact_mod_cast degreeIn_mono (Finset.erase_subset x E)
    have hsum := sum_degreeIn_insert (ω := ω) (Finset.notMem_erase x E)
    rw [Finset.insert_erase hx] at hsum
    have hsum' : ∑ y ∈ E, (degreeIn ω E y : ℤ) =
        ∑ y ∈ E.erase x, (degreeIn ω (E.erase x) y : ℤ) + 2 * degreeIn ω (E.erase x) x := by
      exact_mod_cast hsum
    rw [hsum', ← Finset.add_sum_erase E η hx]
    linarith

end Burnable

/-! ### Growth of the set of toppled vertices -/

section Growth

variable {o : Site d} {n : ℕ}

/-- Properties of the set `F` of vertices that topple from a point mass at `o`: `F` grows from `o`
by adding open neighbors, so it lies in the cluster of `o`, it has at least `#F - 1` open bonds
inside, and it lies in the box of radius `#F - 1` around `o`. -/
private structure Rooted (ω : Config d) (o : Site d) (F : Finset (Site d)) : Prop where
  root : F.Nonempty → o ∈ F
  subset_cluster : ∀ y ∈ F, y ∈ cluster ω o
  card_le : 2 * F.card ≤ ∑ y ∈ F, degreeIn ω F y + 2
  box : ∀ y ∈ F, ∀ i, |y i - o i| + 1 ≤ (F.card : ℤ)

private theorem rooted_empty : Rooted ω o ∅ :=
  ⟨fun h => absurd h Finset.not_nonempty_empty, by simp, by simp, by simp⟩

private theorem Rooted.grow {F : Finset (Site d)} {x : Site d} (hF : Rooted ω o F)
    (hx : x ∈ F ∨ (F = ∅ ∧ x = o) ∨ ∃ z ∈ F, OpenAdj ω x z) : Rooted ω o (insert x F) := by
  rcases hx with hxF | ⟨rfl, rfl⟩ | ⟨z, hzF, hxz⟩
  · rwa [Finset.insert_eq_of_mem hxF]
  · refine ⟨fun _ => Finset.mem_insert_self _ _, fun y hy => ?_, by simp, fun y hy i => ?_⟩
    · rw [Finset.mem_insert, or_iff_left (Finset.notMem_empty y)] at hy
      subst hy
      exact SimpleGraph.Reachable.refl _
    · rw [Finset.mem_insert, or_iff_left (Finset.notMem_empty y)] at hy
      subst hy
      simp
  · by_cases hxF : x ∈ F
    · rwa [Finset.insert_eq_of_mem hxF]
    have hcard : (insert x F).card = F.card + 1 := Finset.card_insert_of_notMem hxF
    refine ⟨fun _ => Finset.mem_insert_of_mem (hF.root ⟨z, hzF⟩), fun y hy => ?_, ?_,
      fun y hy i => ?_⟩
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact (hF.subset_cluster z hzF).trans
          (SimpleGraph.Adj.reachable (G := openGraph ω) hxz.symm)
      · exact hF.subset_cluster y hy
    · rw [sum_degreeIn_insert hxF, hcard]
      have := one_le_degreeIn (ω := ω) hzF hxz
      have := hF.card_le
      omega
    · rw [hcard]
      push_cast
      rcases Finset.mem_insert.1 hy with rfl | hy
      · have h₁ := hF.box z hzF i
        have h₂ := abs_sub_le_one_of_openAdj hxz i
        have h₃ := abs_sub_le (y i) (z i) (o i)
        linarith
      · have := hF.box y hy i
        linarith

/-- Property kept by legal sequences from a point mass at `o`: the set `F` of toppled vertices
is rooted at `o`, and grains only sit at `o`, on `F`, or next to `F`. -/
private structure GrowthInv (ω : Config d) (o : Site d) (η : Site d → ℤ)
    (F : Finset (Site d)) : Prop where
  rooted : Rooted ω o F
  support : ∀ y, η y ≠ 0 → y = o ∨ y ∈ F ∨ ∃ z ∈ F, OpenAdj ω y z

private theorem growthInv_pointMass (o : Site d) (n : ℕ) : GrowthInv ω o (pointMass o n) ∅ := by
  refine ⟨rooted_empty, fun y hy => Or.inl ?_⟩
  by_contra hyo
  exact hy (pointMass_apply_of_ne hyo)

private theorem GrowthInv.fire {η : Site d → ℤ} {F : Finset (Site d)} {x : Site d}
    (h : GrowthInv ω o η F) (hx : CanFire ω η x) : GrowthInv ω o (fire ω x η) (insert x F) := by
  have hx0 : η x ≠ 0 := by
    have h₁ := one_le_degree hx.1
    have h₂ := hx.2
    omega
  have hgrow : x ∈ F ∨ (F = ∅ ∧ x = o) ∨ ∃ z ∈ F, OpenAdj ω x z := by
    rcases h.support x hx0 with hxo | hxF | hz
    · by_cases hxF : x ∈ F
      · exact Or.inl hxF
      · refine Or.inr (Or.inl ⟨?_, hxo⟩)
        by_contra hne
        exact hxF (hxo ▸ h.rooted.root (Finset.ne_empty_iff_nonempty.1 hne))
    · exact Or.inl hxF
    · exact Or.inr (Or.inr hz)
  refine ⟨h.rooted.grow hgrow, fun y hy => ?_⟩
  by_cases hyx : y = x
  · exact Or.inr (Or.inl (hyx ▸ Finset.mem_insert_self x F))
  by_cases hadj : OpenAdj ω y x
  · exact Or.inr (Or.inr ⟨x, Finset.mem_insert_self x F, hadj⟩)
  rw [fire_apply_of_ne_of_not_openAdj η hyx hadj] at hy
  rcases h.support y hy with hyo | hyF | ⟨z, hzF, hyz⟩
  · exact Or.inl hyo
  · exact Or.inr (Or.inl (Finset.mem_insert_of_mem hyF))
  · exact Or.inr (Or.inr ⟨z, Finset.mem_insert_of_mem hzF, hyz⟩)

private theorem IsLegalSequence.growthInv {xs : List (Site d)}
    (h : IsLegalSequence ω (pointMass o n) xs) :
    GrowthInv ω o (finalConfig ω (pointMass o n) xs) xs.toFinset := by
  have := h.invariant (P := GrowthInv ω o) (fun _ _ _ hη hx => hη.fire hx) (F := ∅)
    (growthInv_pointMass o n)
  rwa [Finset.empty_union] at this

/-- Every vertex that topples in a legal sequence from `n` grains at `o` lies in the open
cluster of `o`. -/
theorem IsLegalSequence.mem_cluster {xs : List (Site d)} (h : IsLegalSequence ω (pointMass o n) xs)
    {x : Site d} (hx : x ∈ xs) : x ∈ cluster ω o :=
  h.growthInv.rooted.subset_cluster x (List.mem_toFinset.2 hx)

/-- The sum of a nonnegative finitely supported function over a finite set is at most its
total sum. -/
theorem sum_le_finsum_of_nonneg {f : Site d → ℤ} (hf : f.HasFiniteSupport) (h0 : ∀ x, 0 ≤ f x)
    (s : Finset (Site d)) : ∑ x ∈ s, f x ≤ ∑ᶠ x, f x := by
  classical
  rw [finsum_eq_sum_of_support_subset f (s := s ∪ Set.Finite.toFinset hf) fun x hx =>
    Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hf).2 hx))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun x _ _ => h0 x

/-- **Burning bound.** A legal sequence from `n` grains at `o` topples at most `n + 1` distinct
vertices. -/
theorem IsLegalSequence.card_toFinset_le {xs : List (Site d)}
    (h : IsLegalSequence ω (pointMass o n) xs) : xs.toFinset.card ≤ n + 1 := by
  have h₁ := h.isBurnable.sum_degreeIn_le subset_rfl
  have h₂ : ∑ x ∈ xs.toFinset, finalConfig ω (pointMass o n) xs x ≤ n := by
    rw [← finsum_pointMass o n, ← finsum_finalConfig (hasFiniteSupport_pointMass o n) xs]
    exact sum_le_finsum_of_nonneg (hasFiniteSupport_finalConfig (hasFiniteSupport_pointMass o n) xs)
      (h.finalConfig_nonneg (pointMass_nonneg o n)) _
  have h₃ : (2 * xs.toFinset.card : ℤ) ≤ ∑ y ∈ xs.toFinset, (degreeIn ω xs.toFinset y : ℤ) + 2 := by
    exact_mod_cast h.growthInv.rooted.card_le
  have : (xs.toFinset.card : ℤ) ≤ n + 1 := by linarith
  exact_mod_cast this

/-- A vertex that topples in a legal sequence from `n` grains at `o` lies in the box of radius
`n` around `o`. -/
theorem IsLegalSequence.abs_sub_le_of_mem {xs : List (Site d)}
    (h : IsLegalSequence ω (pointMass o n) xs) {x : Site d} (hx : x ∈ xs) (i : Fin d) :
    |x i - o i| ≤ n := by
  have h₁ := h.growthInv.rooted.box x (List.mem_toFinset.2 hx) i
  have h₂ : (xs.toFinset.card : ℤ) ≤ n + 1 := by exact_mod_cast h.card_toFinset_le
  linarith

/-- Along a legal sequence from `n` grains at `o`, the grains stay in the box of radius `n + 1`
around `o`. -/
theorem IsLegalSequence.abs_sub_le_of_finalConfig_ne_zero {xs : List (Site d)}
    (h : IsLegalSequence ω (pointMass o n) xs) {y : Site d}
    (hy : finalConfig ω (pointMass o n) xs y ≠ 0) (i : Fin d) : |y i - o i| ≤ n + 1 := by
  rcases h.growthInv.support y hy with rfl | hyF | ⟨z, hzF, hyz⟩
  · rw [sub_self, abs_zero]
    positivity
  · have := h.abs_sub_le_of_mem (List.mem_toFinset.1 hyF) i
    linarith
  · have h₁ := h.abs_sub_le_of_mem (List.mem_toFinset.1 hzF) i
    have h₂ := abs_sub_le_one_of_openAdj hyz i
    have h₃ := abs_sub_le (y i) (z i) (o i)
    linarith

end Growth

/-! ### Odometers -/

section Odometer

variable {o : Site d} {n : ℕ} {u : Site d → ℕ}

/-- The set of vertices that topple for an odometer function is finite. -/
theorem IsOdometer.finite_setOf_pos (hu : IsOdometer ω o n u) : {x | 0 < u x}.Finite := by
  obtain ⟨xs, -, -, rfl⟩ := hu
  rw [setOf_firingCount_pos]
  exact xs.toFinset.finite_toSet

/-- An odometer function of `n` grains is positive at most at `n + 1` vertices. -/
theorem IsOdometer.ncard_setOf_pos_le (hu : IsOdometer ω o n u) : {x | 0 < u x}.ncard ≤ n + 1 := by
  obtain ⟨xs, hxs, -, rfl⟩ := hu
  rw [setOf_firingCount_pos, Set.ncard_coe_finset]
  exact hxs.card_toFinset_le

/-- An odometer function is positive only in the open cluster of `o`. -/
theorem IsOdometer.setOf_pos_subset_cluster (hu : IsOdometer ω o n u) :
    {x | 0 < u x} ⊆ cluster ω o := by
  obtain ⟨xs, hxs, -, rfl⟩ := hu
  exact fun x hx => hxs.mem_cluster (firingCount_pos_iff.1 hx)

/-- An odometer function vanishes outside the open cluster of `o`. -/
theorem IsOdometer.eq_zero_of_notMem_cluster (hu : IsOdometer ω o n u) {x : Site d}
    (hx : x ∉ cluster ω o) : u x = 0 := by
  by_contra h
  exact hx (hu.setOf_pos_subset_cluster (Nat.pos_of_ne_zero h))

/-- An odometer function of `n` grains is positive only in the box of radius `n` around `o`. -/
theorem IsOdometer.abs_sub_le (hu : IsOdometer ω o n u) {x : Site d} (hx : 0 < u x)
    (i : Fin d) : |x i - o i| ≤ n := by
  obtain ⟨xs, hxs, -, rfl⟩ := hu
  exact hxs.abs_sub_le_of_mem (firingCount_pos_iff.1 hx) i

/-- The stabilization of an odometer function is burnable on the set where it is positive. -/
theorem IsOdometer.isBurnable (hu : IsOdometer ω o n u) :
    IsBurnable ω (heights ω o n u) {x | 0 < u x} := by
  obtain ⟨xs, hxs, -, rfl⟩ := hu
  rw [setOf_firingCount_pos]
  exact hxs.isBurnable

/-- Every nonempty finite set `E` of vertices where an odometer function is positive contains a
vertex `x` at which the stabilization is at least the number of open neighbors of `x` in `E`. -/
theorem IsOdometer.exists_degreeIn_le_heights (hu : IsOdometer ω o n u) {E : Finset (Site d)}
    (hE : E.Nonempty) (hEu : ∀ x ∈ E, 0 < u x) :
    ∃ x ∈ E, (degreeIn ω E x : ℤ) ≤ heights ω o n u x :=
  hu.isBurnable E hE hEu

/-- For every finite set `E` of vertices where an odometer function is positive, the number of
open bonds with both ends in `E` is at most the sum of the stabilization over `E`. -/
theorem IsOdometer.sum_degreeIn_le (hu : IsOdometer ω o n u) {E : Finset (Site d)}
    (hEu : ∀ x ∈ E, 0 < u x) :
    ∑ x ∈ E, (degreeIn ω E x : ℤ) ≤ 2 * ∑ x ∈ E, heights ω o n u x :=
  hu.isBurnable.sum_degreeIn_le hEu

end Odometer

end SandpileBall

end

end Papers.sandpile_density
