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

public import Papers.sandpile_density.PortClusterUpdate
public import Papers.sandpile_density.PortClusterFirst

/-!
# The excess degree and the unique first step

Closing a bond at the origin leaves the other possible first steps unchanged.
The loss in percolation probability is therefore exactly the probability that
the closed bond was the only possible first step. Summing this identity over
all bonds at the origin computes the conditional mean degree.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open MeasureTheory

variable {d : ℕ} {p : ℝ}

/-- The origin can reach infinity in direction `s` and in no other direction. -/
def UniqueFirst (s : Step d) : Set (Config d) :=
  First s ∩ {ω | ∀ t, t ≠ s → ω ∉ First t}

/-- Conditional probability of having exactly one possible first step. -/
noncomputable def uniqueRate (d : ℕ) (p : ℝ) : ℝ :=
  (∑ s : Step d, (bernoulliPercolation d p).real (UniqueFirst s)) / theta d p

theorem uniqueFirst_measurable (s : Step d) : MeasurableSet (UniqueFirst s) := by
  refine (first_measurable s).inter ?_
  have h : {ω | ∀ t, t ≠ s → ω ∉ First t} =
      ⋂ (t : Step d) (_ : t ≠ s), (First t)ᶜ := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => (first_measurable t).compl

theorem uniqueFirst_subset (s : Step d) : UniqueFirst s ⊆ InfClusterEvent d :=
  fun _ h => first_subset_infClusterEvent s h.1

theorem uniqueFirst_disjoint (d : ℕ) :
    Pairwise (fun s t : Step d => Disjoint (UniqueFirst s) (UniqueFirst t)) := by
  intro s t hst
  exact Set.disjoint_left.mpr fun _ hs ht => hs.2 t hst.symm ht.1

theorem uniqueFirst_probability (d : ℕ) (p : ℝ) :
    (bernoulliPercolation d p).real (⋃ s : Step d, UniqueFirst s) =
      ∑ s : Step d, (bernoulliPercolation d p).real (UniqueFirst s) :=
  measureReal_iUnion_fintype (uniqueFirst_disjoint d) uniqueFirst_measurable

/-- The disjoint union in `uniqueRate` is exactly the event `J = 1`. -/
theorem uniqueRate_eq_conditional (d : ℕ) (p : ℝ) :
    uniqueRate d p =
      (ProbabilityTheory.cond (bernoulliPercolation d p) (InfClusterEvent d)).real
        {ω | ∃! s : Step d, ω ∈ First s} := by
  have he : {ω | ∃! s : Step d, ω ∈ First s} = ⋃ s : Step d, UniqueFirst s := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs, hu⟩
      exact ⟨s, hs, fun t hne ht => hne (hu t ht)⟩
    · rintro ⟨s, hs, hu⟩
      exact ⟨s, hs, fun t ht => Classical.byContradiction fun hne => hu t hne ht⟩
  have hsub : (⋃ s : Step d, UniqueFirst s) ⊆ InfClusterEvent d :=
    Set.iUnion_subset uniqueFirst_subset
  rw [uniqueRate, ← uniqueFirst_probability, he, measureReal_def, measureReal_def,
    ProbabilityTheory.cond_apply (measurableSet_infClusterEvent d), Set.inter_eq_right.mpr hsub,
    ENNReal.toReal_mul, ENNReal.toReal_inv, theta, thetaOf, div_eq_mul_inv, mul_comm]

/-- The ratio defining `meanHalfDeg` agrees with the integral under the
percolation law conditioned on the origin belonging to an infinite cluster. -/
theorem meanHalfDeg_eq_conditional (d : ℕ) (p : ℝ) :
    meanHalfDeg d p = (1 / 2 : ℝ) *
      ∫ ω, degZeroR ω ∂ProbabilityTheory.cond (bernoulliPercolation d p) (InfClusterEvent d) := by
  rw [meanHalfDeg, thetaMulMOf, theta, thetaOf, ProbabilityTheory.cond,
    integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  ring

/-- Closing a different bond at the origin leaves the first step `t` unchanged. -/
theorem first_update_other {s t : Step d} (ht : t ≠ s) (ω : Config d) :
    Function.update ω (stepBond 0 s) false ∈ First t ↔ ω ∈ First t := by
  apply first_agree
  intro e he
  have hne : e ≠ stepBond 0 s := by
    rintro rfl
    rcases he with he | he
    · exact he (stepBond_mem_incidentBonds 0 s)
    · exact ht (stepBond_injective 0 he.symm)
  exact Function.update_of_ne hne _ _

/-- Closing the bond in direction `s` removes exactly the event `UniqueFirst s`. -/
theorem close_first_event (s : Step d) :
    {ω : Config d | Function.update ω (stepBond 0 s) false ∈ InfClusterEvent d} =
      InfClusterEvent d \ UniqueFirst s := by
  ext ω
  let ω' := Function.update ω (stepBond 0 s) false
  have hagree (t : Step d) (ht : t ≠ s) : ω' ∈ First t ↔ ω ∈ First t :=
    first_update_other ht ω
  have hn : ω' ∉ First s := by
    intro h
    simpa [ω'] using first_open h
  change ω' ∈ InfClusterEvent d ↔ ω ∈ InfClusterEvent d ∧ ω ∉ UniqueFirst s
  rw [first_union, Set.mem_iUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨t, ht⟩
    have hne : t ≠ s := fun he => hn (he ▸ ht)
    have hω := (hagree t hne).mp ht
    exact ⟨⟨t, hω⟩, fun h => h.2 t hne hω⟩
  · rintro ⟨⟨t, ht⟩, h⟩
    by_cases hne : t ≠ s
    · exact ⟨t, (hagree t hne).mpr ht⟩
    · have hts := not_ne_iff.mp hne
      subst t
      by_contra hnone
      exact h ⟨ht, fun u hu hum => hnone ⟨u, (hagree u hu).mpr hum⟩⟩

/-- Single-bond contribution to the conditional degree calculation. -/
theorem open_and_infinite (hp : 0 ≤ p) (hp1 : p ≤ 1) (s : Step d) :
    (bernoulliPercolation d p).real (InfClusterEvent d ∩ {ω | ω (stepBond 0 s) = true}) =
      p * theta d p + (1 - p) * (bernoulliPercolation d p).real (UniqueFirst s) := by
  have hc : MeasurableSet {ω : Config d | ω (stepBond 0 s) = false} :=
    (show Measurable (fun ω : Config d => ω (stepBond 0 s)) from measurable_pi_apply _)
      (measurableSet_singleton false)
  have he : InfClusterEvent d \ {ω | ω (stepBond 0 s) = false} =
      InfClusterEvent d ∩ {ω | ω (stepBond 0 s) = true} := by
    ext ω
    simp
  have h := measureReal_sdiff_add_inter (μ := bernoulliPercolation d p)
    (s := InfClusterEvent d) hc
  rw [he, update_prob_false hp hp1 _ _ (measurableSet_infClusterEvent d),
    close_first_event, measureReal_sdiff (uniqueFirst_subset s) (uniqueFirst_measurable s)] at h
  change _ = p * (bernoulliPercolation d p).real (InfClusterEvent d) + _
  linarith

/-- The expected degree restricted to the event that the origin percolates. -/
theorem integral_inf_degree (hp : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    (∫ ω in InfClusterEvent d, degZeroR ω ∂bernoulliPercolation d p) =
      2 * (d : ℝ) * p * theta d p +
        (1 - p) * ∑ s : Step d, (bernoulliPercolation d p).real (UniqueFirst s) := by
  have hm (e : Bond d) : MeasurableSet {ω : Config d | ω e = true} :=
    (show Measurable (fun ω : Config d => ω e) from measurable_pi_apply _)
      (measurableSet_singleton true)
  have hterm (e : Bond d) :
      (fun ω : Config d => if ω e then (1 : ℝ) else 0) =
      {ω : Config d | ω e = true}.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : ω e = true <;> simp [Set.indicator, h]
  unfold degZeroR
  rw [integral_finsetSum]
  · rw [incidentBonds, Finset.sum_image (stepBond_injective 0).injOn]
    have hprob (s : Step d) :
        (∫ ω in InfClusterEvent d, (if ω (stepBond 0 s) then (1 : ℝ) else 0)
          ∂bernoulliPercolation d p) =
        p * theta d p + (1 - p) * (bernoulliPercolation d p).real (UniqueFirst s) := by
      rw [hterm, setIntegral_indicator (hm _), setIntegral_const, smul_eq_mul, mul_one]
      exact open_and_infinite hp hp1 s
    simp_rw [hprob]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← Finset.mul_sum]
    push_cast
    ring
  · intro e _
    rw [hterm]
    exact (integrable_const (1 : ℝ)).indicator (hm e)

/-- Twice the mean half-degree exceeds the unconditioned mean degree by
`(1 - p)` times the conditional probability of a unique first step. -/
theorem degree_identity (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < theta d p) :
    2 * meanHalfDeg d p - 2 * (d : ℝ) * p = (1 - p) * uniqueRate d p := by
  unfold meanHalfDeg thetaMulMOf uniqueRate
  rw [integral_inf_degree hp hp1]
  field_simp
  ring

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
