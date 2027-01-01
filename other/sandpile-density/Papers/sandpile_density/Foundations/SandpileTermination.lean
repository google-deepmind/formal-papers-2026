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

public import Papers.sandpile_density.Foundations.SandpileBurning

/-!
# Existence of the odometer function

A form of Lemma 4.1: the sandpile started from `n` grains at `o` stabilizes, that is, some legal
sequence of topplings ends in a sandpile that is stable on the infinite cluster
(`exists_isOdometer`).

Otherwise a legal toppling is always available, which gives an infinite sequence of topplings all
of whose prefixes are legal. The sandpiles they produce are supported in the box of radius `n + 1`
about `o` (`IsLegalSequence.abs_sub_le_of_finalConfig_ne_zero`) and take values in `[0, n]`, so
two of them coincide. The topplings `ys` between them satisfy
`laplacian ω (firingCount ys) = 0`. This is impossible, since an open bond leaves the set of
vertices of `ys` and its outer endpoint receives grains (`exists_laplacian_firingCount_neg`).
-/

namespace Papers.sandpile_density

@[expose] public section

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-- Toppling a nonempty list of vertices of the infinite cluster changes the sandpile: some vertex
outside the list receives grains. -/
theorem exists_laplacian_firingCount_neg {ys : List (Site d)} (hne : ys ≠ [])
    (hys : ∀ y ∈ ys, y ∈ infiniteCluster ω) :
    ∃ b, laplacian ω (fun x => (firingCount ys x : ℤ)) b < 0 := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil ys hne
  obtain ⟨a, ha, b, hb, hab⟩ := exists_openAdj_mem_notMem (List.mem_toFinset.2 hx) (hys x hx)
  refine ⟨b, ?_⟩
  have hb₀ : (firingCount ys b : ℤ) = 0 := by
    rw [Nat.cast_eq_zero, firingCount_eq_zero_iff]
    exact fun h => hb (List.mem_toFinset.2 h)
  have ha₁ : (1 : ℤ) ≤ firingCount ys a := by
    exact_mod_cast firingCount_pos_iff.2 (List.mem_toFinset.1 ha)
  have := laplacian_apply_le_neg (ω := ω) (fun z => Nat.cast_nonneg (firingCount ys z)) hb₀
    hab.symm
  linarith

/-- The sandpile started from `n` grains at `o` stabilizes: there is a legal sequence of
topplings whose final sandpile is stable on the infinite cluster. -/
theorem exists_isOdometer {d : ℕ} (ω : Config d) (o : Site d) (n : ℕ) :
    ∃ u, IsOdometer ω o n u := by
  by_contra hno
  -- Every legal sequence can be extended by one legal toppling.
  have hext : ∀ xs, IsLegalSequence ω (pointMass o n) xs →
      ∃ x, CanFire ω (finalConfig ω (pointMass o n) xs) x := by
    intro xs hxs
    by_contra hstuck
    refine hno ⟨firingCount xs, xs, hxs, fun x hx => ?_, rfl⟩
    by_contra hle
    exact hstuck ⟨x, hx, not_lt.1 hle⟩
  choose! next hnext using hext
  -- An infinite sequence of topplings all of whose prefixes are legal.
  obtain ⟨seq, hseq₀, hseq⟩ : ∃ seq : ℕ → List (Site d),
      seq 0 = [] ∧ ∀ k, seq (k + 1) = seq k ++ [next (seq k)] :=
    ⟨fun k => Nat.rec [] (fun _ xs => xs ++ [next xs]) k, rfl, fun _ => rfl⟩
  have hlegal : ∀ k, IsLegalSequence ω (pointMass o n) (seq k) := by
    intro k
    induction k with
    | zero => rw [hseq₀]; trivial
    | succ k ih =>
      rw [hseq, isLegalSequence_append_singleton]
      exact ⟨ih, hnext _ ih⟩
  have hprefix : ∀ a k, ∃ ys, seq (a + k) = seq a ++ ys ∧ ys.length = k := by
    intro a k
    induction k with
    | zero => exact ⟨[], by simp⟩
    | succ k ih =>
      obtain ⟨ys, hys, hlen⟩ := ih
      refine ⟨ys ++ [next (seq (a + k))], ?_, by simp [hlen]⟩
      rw [← add_assoc, hseq, hys, List.append_assoc]
  -- The sandpiles visited take finitely many values.
  let η : ℕ → Site d → ℤ := fun k => finalConfig ω (pointMass o n) (seq k)
  let B : Finset (Site d) := Fintype.piFinset fun i => Finset.Icc (o i - (n + 1)) (o i + (n + 1))
  have hB : ∀ k y, y ∉ B → η k y = 0 := by
    intro k y hy
    by_contra hne
    refine hy (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_)
    have := abs_le.1 ((hlegal k).abs_sub_le_of_finalConfig_ne_zero hne i)
    constructor <;> linarith [this.1, this.2]
  have hmem : ∀ k, (fun y : B => η k y) ∈ {f : B → ℤ | ∀ y, f y ∈ Set.Icc 0 (n : ℤ)} := by
    intro k y
    refine ⟨(hlegal k).finalConfig_nonneg (pointMass_nonneg o n) y, ?_⟩
    have := (hlegal k).finalConfig_le_finsum (pointMass_nonneg o n)
      (hasFiniteSupport_pointMass o n) y
    rwa [finsum_pointMass] at this
  obtain ⟨a, b, hab, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem
    (Set.Finite.pi' fun _ => Set.finite_Icc 0 (n : ℤ))
  have hconf : η a = η b := by
    funext y
    by_cases hy : y ∈ B
    · exact congrFun heq ⟨y, hy⟩
    · rw [hB a y hy, hB b y hy]
  -- The topplings performed between times `a` and `b` leave the sandpile unchanged.
  obtain ⟨ys, hys, hlen⟩ := hprefix a (b - a)
  rw [Nat.add_sub_cancel' hab.le] at hys
  have hne : ys ≠ [] := by
    rintro rfl
    rw [List.length_nil] at hlen
    omega
  have hlegal_ys : IsLegalSequence ω (η a) ys := by
    have := hlegal b
    rw [hys, isLegalSequence_append] at this
    exact this.2
  obtain ⟨c, hc⟩ := exists_laplacian_firingCount_neg hne fun y hy =>
    hlegal_ys.mem_infiniteCluster hy
  have h := congrFun hconf c
  have h' : η b c = η a c - laplacian ω (fun x => (firingCount ys x : ℤ)) c := by
    simp only [η]
    rw [hys, finalConfig_append]
    rfl
  linarith

end SandpileBall

end

end Papers.sandpile_density
