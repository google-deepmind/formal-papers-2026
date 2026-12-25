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

public import Papers.sandpile_density.PortClusterIdentity

/-!
# A lower bound for the mean degree on the infinite cluster

For a set of directions `K`, write `J(K)` for the probability of at least one
successful first step and `U(K)` for the probability of exactly one. Deleting
a direction `s` decreases `J` by the probability that `s` was the unique
successful step. Conversely, closing the corresponding bond ensures that
a step unique in `K.erase s` stays unique in `K`. Averaging the resulting
inequalities over `s` gives, for `n = K.card` and `q = 1 - p`,

`(1 - q^n) q U(K) ≥ n p q^n J(K)`.

Taking all `2d` directions and using `degree_identity` gives the result.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open MeasureTheory Finset

section Deletion

variable {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]

private def anyStep (A : ι → Set Ω) (K : Finset ι) : Set Ω := ⋃ i ∈ K, A i

private def soleStep (A : ι → Set Ω) (K : Finset ι) (i : ι) : Set Ω :=
  anyStep A K \ anyStep A (K.erase i)

omit [DecidableEq ι] in
private lemma anyStep_measurable {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (K : Finset ι) : MeasurableSet (anyStep A K) :=
  MeasurableSet.biUnion K.countable_toSet (fun i _ => hA i)

omit [MeasurableSpace Ω] in
private lemma mem_soleStep {A : ι → Set Ω} {K : Finset ι} {i : ι} (hi : i ∈ K) {ω : Ω} :
    ω ∈ soleStep A K i ↔ ω ∈ A i ∧ ∀ j ∈ K, j ≠ i → ω ∉ A j := by
  simp only [soleStep, anyStep, Set.mem_sdiff, Set.mem_iUnion, exists_prop, mem_erase]
  constructor
  · rintro ⟨⟨j, hj, hj'⟩, h⟩
    have hji : j = i := by
      by_contra hji
      exact h ⟨j, ⟨hji, hj⟩, hj'⟩
    exact ⟨hji ▸ hj', fun k hk hki hk' => h ⟨k, ⟨hki, hk⟩, hk'⟩⟩
  · rintro ⟨h, hx⟩
    refine ⟨⟨i, hi, h⟩, ?_⟩
    rintro ⟨j, ⟨hji, hj⟩, hj'⟩
    exact hx j hj hji hj'

private noncomputable def soleSum (μ : Measure Ω) (A : ι → Set Ω) (K : Finset ι) : ℝ :=
  ∑ i ∈ K, μ.real (soleStep A K i)

omit [DecidableEq ι] in
/-- Sum the deletion inequalities for a set of size `n+1`. -/
private lemma average_deletions {K : Finset ι} {n : ℕ} (hcard : K.card = n + 1)
    (hn : 0 < n) {p q J U : ℝ} (hpq : p + q = 1) (hq : 0 ≤ q)
    (u : ι → ℝ) (hu : ∑ i ∈ K, u i = U)
    (h : ∀ i ∈ K, n * p * q ^ n * (J - u i) ≤ (1 - q ^ n) * (U - u i)) :
    ((n + 1 : ℕ) : ℝ) * p * q ^ (n + 1) * J ≤ (1 - q ^ (n + 1)) * (q * U) := by
  have hsum := Finset.sum_le_sum h
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, hu, Finset.sum_const, Finset.sum_const, hcard,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  rw [pow_succ]
  push_cast at hsum ⊢
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsub : p = 1 - q := by linarith
  rw [hsub] at hsum ⊢
  apply le_of_mul_le_mul_left _ hnr
  linarith only [mul_le_mul_of_nonneg_left hsum hq]

private lemma soleSum_lower {μ : Measure Ω} [IsFiniteMeasure μ] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) {p q : ℝ} (hpq : p + q = 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hkeep : ∀ (K : Finset ι) (i : ι), i ∈ K → ∀ j ∈ K.erase i,
      q * μ.real (soleStep A (K.erase i) j) ≤ μ.real (soleStep A K j))
    (K : Finset ι) :
    K.card * p * q ^ K.card * μ.real (anyStep A K) ≤
      (1 - q ^ K.card) * (q * soleSum μ A K) := by
  generalize he : K.card = n
  induction n generalizing K with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp he
      suffices p * q * μ.real (A i) ≤ (1 - q) * (q * μ.real (A i)) by
        simpa [soleSum, soleStep, anyStep] using this
      rw [show p = 1 - q by linarith]
      exact le_of_eq (by ring)
    refine average_deletions he (Nat.pos_of_ne_zero hn) hpq hq
      (fun i => μ.real (soleStep A K i)) rfl ?_
    intro i hi
    have hsub : anyStep A (K.erase i) ⊆ anyStep A K := by
      intro ω hω
      simp only [anyStep, Set.mem_iUnion, exists_prop] at hω ⊢
      obtain ⟨j, hj, hjω⟩ := hω
      exact ⟨j, mem_of_mem_erase hj, hjω⟩
    have hdel : μ.real (anyStep A K) - μ.real (soleStep A K i) =
        μ.real (anyStep A (K.erase i)) := by
      rw [soleStep, measureReal_sdiff hsub (anyStep_measurable hA _), sub_sub_cancel]
    have hkeep' : q * soleSum μ A (K.erase i) ≤ soleSum μ A K - μ.real (soleStep A K i) := by
      unfold soleSum
      rw [Finset.mul_sum, le_sub_iff_add_le, ← Finset.sum_erase_add K _ hi]
      exact add_le_add_left (Finset.sum_le_sum (hkeep K i hi)) _
    rw [hdel]
    exact (ih (K.erase i) (by rw [Finset.card_erase_of_mem hi, he]; simp)).trans
      (mul_le_mul_of_nonneg_left hkeep' (sub_nonneg.mpr (pow_le_one₀ hq hq1)))

end Deletion

/-- Closing the deleted bond preserves a unique step in the remaining set. -/
private lemma soleStep_survives {d : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (K : Finset (Step d)) (i : Step d) (_hi : i ∈ K) (j : Step d) (hj : j ∈ K.erase i) :
    (1 - p) * (bernoulliPercolation d p).real (soleStep First (K.erase i) j) ≤
      (bernoulliPercolation d p).real (soleStep First K j) := by
  let μ := bernoulliPercolation d p
  let S := soleStep First K j
  have hm : MeasurableSet S := (anyStep_measurable first_measurable K).diff
    (anyStep_measurable first_measurable (K.erase j))
  calc
    _ ≤ (1 - p) * μ.real {ω | Function.update ω (stepBond 0 i) false ∈ S} := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hp1)
      refine measureReal_mono ?_
      intro ω hω
      let ω' := Function.update ω (stepBond 0 i) false
      obtain ⟨hjω, honly⟩ := (mem_soleStep hj).mp hω
      obtain ⟨hji, hjK⟩ := mem_erase.mp hj
      change ω' ∈ soleStep First K j
      refine (mem_soleStep hjK).mpr ⟨(first_update_other hji ω).mpr hjω, ?_⟩
      intro t ht htj htω
      by_cases hti : t = i
      · subst t
        have h := first_open htω
        simp [ω'] at h
      · exact honly t (mem_erase.mpr ⟨hti, ht⟩) htj ((first_update_other hti ω).mp htω)
    _ = μ.real (S ∩ {ω | ω (stepBond 0 i) = false}) :=
      (update_prob_false hp hp1 _ S hm).symm
    _ ≤ μ.real S := measureReal_mono Set.inter_subset_left

/-- If the origin percolates with positive probability, conditioning on
percolation raises its mean half-degree to at least `dp / (1 - (1 - p)^(2d))`. -/
theorem mean_lower {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (ht : 0 < theta d p) :
    (d : ℝ) * p / (1 - (1 - p) ^ (2 * d)) ≤ meanHalfDeg d p := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have hq1 : 1 - p < 1 := sub_lt_self _ hp
  have h := soleSum_lower first_measurable (show p + (1 - p) = 1 by ring)
    hq hq1.le (soleStep_survives (d := d) hp.le hp1.le) Finset.univ
  have hall : anyStep First (univ : Finset (Step d)) = InfClusterEvent d := by
    rw [first_union]
    simp [anyStep]
  have hsole (s : Step d) : soleStep First univ s = UniqueFirst s := by
    ext ω
    rw [mem_soleStep (mem_univ s)]
    simp [UniqueFirst]
  have hcard : (univ : Finset (Step d)).card = 2 * d := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  rw [hall, hcard, soleSum] at h
  simp_rw [hsole] at h
  push_cast at h
  have hu : 2 * (d : ℝ) * p * (1 - p) ^ (2 * d) ≤
      (1 - (1 - p) ^ (2 * d)) * ((1 - p) * uniqueRate d p) := by
    unfold uniqueRate
    rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ ht]
    exact h
  rw [← degree_identity hp.le hp1.le ht] at hu
  have hden : 0 < 1 - (1 - p) ^ (2 * d) :=
    sub_pos.mpr (pow_lt_one₀ hq hq1 (by omega))
  rw [div_le_iff₀ hden]
  linarith only [hu]

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
