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

public import Papers.sandpile_density.PortClusterExpansion
public import Papers.sandpile_density.PortClusterIdentity
public import Papers.sandpile_density.PortClusterDetour
public import Papers.sandpile_density.PortClusterHarris

/-!
# An upper bound for the mean degree on the infinite cluster

A unique first step rules out every open detour to its endpoint.
The detours have disjoint edges, so Harris's inequality gives an
explicit upper bound on the probability of uniqueness. To sum the
bounds, count each configuration with a unique first step once and
each configuration with several first steps at most `2d` times.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open MeasureTheory

/-- Failure probability of the short detours and the nine-edge detour. -/
noncomputable def detourFailure (d : ℕ) (p : ℝ) : ℝ :=
  (1 - p ^ 3) ^ (2 * d - 2) * (1 - p ^ 9)

lemma detourFailure_mem_Icc (d : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    detourFailure d p ∈ Set.Icc (0 : ℝ) 1 := by
  have h (n : ℕ) : 0 ≤ 1 - p ^ n := sub_nonneg.mpr (pow_le_one₀ hp hp1)
  have h' (n : ℕ) : 1 - p ^ n ≤ 1 := sub_le_self _ (pow_nonneg hp _)
  exact ⟨mul_nonneg (pow_nonneg (h 3) _) (h 9),
    (mul_le_of_le_one_left (h 9) (pow_le_one₀ (h 3) (h' 3))).trans (h' 9)⟩

/-- If the step in direction `s` is unique, every detour to its endpoint must fail. -/
theorem uniqueFirst_bound {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (s : Step d) :
    (bernoulliPercolation d p).real (UniqueFirst s) ≤
      detourFailure d p * (bernoulliPercolation d p).real (First s) := by
  obtain ⟨D, h9, h3, hD, hpath⟩ := exists_detour_bonds hd s
  have hsub : UniqueFirst s ⊆ First s ∩ {ω | ∀ i, ¬∀ e ∈ D i, ω e = true} := by
    rintro ω ⟨hs, huniq⟩
    refine ⟨hs, ?_⟩
    intro i hi
    obtain ⟨t, hne, ht, hconn⟩ := hpath i ω hi
    exact huniq t hne (first_detour hs ht hconn)
  have hprod : (∏ i, (1 - p ^ (D i).card)) = detourFailure d p := by
    rw [Fintype.prod_option, h9]
    simp only [h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_comm _ _
  rw [← hprod]
  exact (measureReal_mono hsub).trans
    (disjoint_detour_bound hp hp1 D hD (First s) (first_measurable s) (first_mono s))

/-- The expected number of possible first steps, counted separately on the event
of uniqueness and on its complement within the infinite cluster event. -/
lemma sum_first_le (d : ℕ) (p : ℝ) :
    (∑ s : Step d, (bernoulliPercolation d p).real (First s)) ≤
      (∑ s : Step d, (bernoulliPercolation d p).real (UniqueFirst s)) +
      2 * (d : ℝ) * (theta d p -
        ∑ s : Step d, (bernoulliPercolation d p).real (UniqueFirst s)) := by
  let μ := bernoulliPercolation d p
  let U := ⋃ s : Step d, UniqueFirst s
  have hU : U ⊆ InfClusterEvent d := Set.iUnion_subset uniqueFirst_subset
  have hUm : MeasurableSet U := MeasurableSet.iUnion uniqueFirst_measurable
  have hbound (s : Step d) :
      μ.real (First s) ≤ μ.real (UniqueFirst s) + μ.real (InfClusterEvent d \ U) := by
    have hsub : First s ⊆ UniqueFirst s ∪ (InfClusterEvent d \ U) := by
      intro ω hs
      by_cases h : ω ∈ U
      · obtain ⟨t, ht⟩ := Set.mem_iUnion.mp h
        have hst : s = t := Classical.byContradiction fun hne => ht.2 s hne hs
        exact Or.inl (hst.symm ▸ ht)
      · exact Or.inr ⟨first_subset_infClusterEvent s hs, h⟩
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun s _ => hbound s
  have hcard : Fintype.card (Step d) = 2 * d := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hprob : μ.real U = ∑ s : Step d, μ.real (UniqueFirst s) :=
    uniqueFirst_probability d p
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, measureReal_sdiff hU hUm, hprob] at hsum
  exact hsum

/-- Conditional on percolation, count configurations admitting more than one
possible first step with multiplicity at most the degree of the lattice. -/
theorem uniqueRate_le {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : 0 < theta d p) :
    uniqueRate d p ≤ detourFailure d p * (uniqueRate d p + 2 * d * (1 - uniqueRate d p)) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun s _ => uniqueFirst_bound hd hp hp1 s
  rw [← Finset.mul_sum] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (sum_first_le d p)
    (detourFailure_mem_Icc d hp hp1).1)
  unfold uniqueRate
  rw [div_le_iff₀ ht]
  refine h'.trans_eq ?_
  field_simp

/-- The conditional mean half-degree on the infinite cluster is bounded by the
explicit detour estimate, hence also by `d*p + (1-p)/2`. -/
theorem mean_upper {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : 0 < theta d p) :
    meanHalfDeg d p ≤ (d : ℝ) * p + (d : ℝ) * (1 - p) * detourFailure d p /
      (1 + (2 * (d : ℝ) - 1) * detourFailure d p) ∧
    (d : ℝ) * p + (d : ℝ) * (1 - p) * detourFailure d p /
      (1 + (2 * (d : ℝ) - 1) * detourFailure d p) ≤ (d : ℝ) * p + (1 - p) / 2 := by
  have hs := detourFailure_mem_Icc d hp hp1
  exact degree_upper_of_harris (by omega : 1 ≤ d) (sub_nonneg.mpr hp1) hs.1 hs.2
    (degree_identity hp hp1 ht) (uniqueRate_le hd hp hp1 ht)

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
