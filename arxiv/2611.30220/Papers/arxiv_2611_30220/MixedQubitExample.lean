/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.MixedQubitDistance

/-!
# The mixed-qubit stability example in Section 3.5

For two identical maximally mixed qubit signals the sharp-guessing deficit tends to zero
at the pure-prior endpoint. Every positive-error equality record remains at joint trace
distance at least one half. Adapted from the author's Lean companion to arXiv:2611.30220v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.MixedQubit

open Matrix Filter Set Representations ClassicalCurve Quadratic Pinching Measurement Fidelity
open scoped BigOperators MatrixOrder ComplexOrder Topology

/-- Binary priors for the example. -/
@[expose] def priors (e : ℝ) : Fin 2 → ℝ := ![1 - e, e]

private theorem priors_probability {e : ℝ} (he : e ∈ Ioo 0 (1 / 2)) :
    priors e ∈ Set.range (simplexCoordinates (Fin 2)) := by
  apply mem_simplexWeights.mpr
  constructor
  · intro x
    fin_cases x <;> simp only [priors, Fin.zero_eta, Fin.isValue, cons_val_zero, sub_nonneg,
      Fin.mk_one, cons_val_one, cons_val_fin_one] <;> linarith [he.1, he.2]
  · simp [priors, Fin.sum_univ_two]

private theorem common_error {e : ℝ} (he : e ∈ Ioo 0 (1 / 2)) {σ : Matrix (Fin 2) (Fin 2) ℂ}
    (hσ : σ.PosSemidef ∧ σ.trace = 1) :
    1 - guessingProbability (signalBlocks (priors e) (fun _ ↦ σ)) = e := by
  have hmax (x : Fin 2) : priors e x ≤ priors e 0 := by
    fin_cases x <;> simp [priors]
    linarith [he.2]
  rw [guessing_identical _ _ hσ.1 hσ.2 0 hmax]
  simp [priors]

/-- The difference between the sharp curve at error `e` and the conditional subentropy of
the mixed-qubit ensemble with priors `(1-e,e)`. -/
@[expose] def deficit (e : ℝ) :=
  phi 0 e - conditionalQ (signalBlocks (priors e) (fun _ ↦ mixedQubit))

theorem deficit_bounds {e : ℝ} (he : e ∈ Ioo 0 (1 / 2)) : 0 < deficit e ∧ deficit e ≤ e := by
  let p := priors e
  let ρ := fun _ : Fin 2 ↦ mixedQubit
  let A := signalBlocks p ρ
  have herr : 1 - guessingProbability A = e := common_error he mixed_density
  have hp := priors_probability he
  have hρ : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1 := fun _ ↦ mixed_density
  have h := optimal_discrimination_bound 0 (by decide) p hp ρ hρ
  change 0 ≤ conditionalQ A ∧ conditionalQ A ≤ phi 0 (1 - guessingProbability A) ∧ _ at h
  have hne : conditionalQ A ≠ phi 0 (1 - guessingProbability A) := by
    intro heq
    obtain ⟨_, v, hv, hall, _, _⟩ :=
      (positive_equality_iff 0 (by decide) p hp ρ hρ (herr ▸ he.1)).mp heq
    exact mixed_ne_projector hv (hall 0)
  rw [herr] at h hne
  obtain ⟨hqNonneg, hqLePhi, hphiLeError, _⟩ := h
  exact ⟨sub_pos.mpr (lt_of_le_of_ne hqLePhi hne), (sub_le_self _ hqNonneg).trans hphiLeError⟩

theorem deficit_tendsto_zero : Tendsto deficit (𝓝[>] 0) (𝓝 0) := by
  have near : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo 0 (1 / 2) := Ioo_mem_nhdsGT_of_mem ⟨le_rfl, by norm_num⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun e : ℝ ↦ e) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    (near.mono fun _ h ↦ (deficit_bounds h).1.le) (near.mono fun _ h ↦ (deficit_bounds h).2)

/-- All normalized binary qubit CQ records saturating the sharp bound at their own
strictly positive optimal error. Their priors are free to vary. -/
@[expose] def positiveEqualityRecords : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :=
  {R | ∃ (q : Fin 2 → ℝ) (σ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
    q ∈ Set.range (simplexCoordinates (Fin 2)) ∧ (∀ x, (σ x).PosSemidef ∧ (σ x).trace = 1) ∧
    let A := signalBlocks q σ
    0 < 1 - guessingProbability A ∧ conditionalQ A = phi 0 (1 - guessingProbability A) ∧
      R = jointState A}

/-- Keeping the priors and replacing both signals by the same pure state attains equality. -/
theorem same_prior_pure_equality {e : ℝ} (he : e ∈ Ioo 0 (1 / 2)) {v : Fin 2 → ℂ}
    (hv : amplitude v v = 1) : record (priors e) (projector v) ∈ positiveEqualityRecords := by
  let σ := fun _ : Fin 2 ↦ projector v
  have hσ : ∀ x, (σ x).PosSemidef ∧ (σ x).trace = 1 := fun _ ↦ projector_density v hv
  have herr := common_error he (projector_density v hv)
  have hpos : 0 < 1 - guessingProbability (signalBlocks (priors e) σ) := he.1.trans_eq herr.symm
  refine ⟨priors e, σ, priors_probability he, hσ, hpos, ?_, rfl⟩
  apply (positive_equality_iff 0 (by decide) _ (priors_probability he) σ hσ hpos).mpr
  rw [show 1 - guessingProbability (signalBlocks (priors e) σ) = e from herr]
  refine ⟨0, v, hv, fun _ ↦ rfl, rfl, ?_⟩
  intro j hj
  fin_cases j <;> simp_all [priors]

/-- The minimum is over the full equality set, including ensembles with different priors. -/
theorem nearest_positive_equality {e : ℝ} (he : e ∈ Ioo 0 (1 / 2)) :
    IsLeast (traceDistance (record (priors e) mixedQubit) '' positiveEqualityRecords) (1 / 2) := by
  constructor
  · let v : Fin 2 → ℂ := ![1, 0]
    have hv : amplitude v v = 1 := by simp [v, amplitude, dotProduct, Fin.sum_univ_two]
    exact ⟨_, same_prior_pure_equality he hv, mixed_pure_distance (priors_probability he) hv⟩
  · rintro _ ⟨_, ⟨q, σ, hq, hσ, hpos, heq, rfl⟩, rfl⟩
    obtain ⟨_, v, hv, hall, _, _⟩ := (positive_equality_iff 0 (by decide) q hq σ hσ hpos).mp heq
    rw [show σ = fun _ ↦ projector v from funext hall]
    exact mixed_pure_distance_lower (priors_probability he) hq hv

/-- The mixed-qubit example of Section 3.5, with the operational error, two-sided deficit
estimate, right-hand limit, and attained joint trace-distance minimum. -/
theorem mixed_qubit_example :
    Tendsto deficit (𝓝[>] 0) (𝓝 0) ∧ ∀ e ∈ Ioo (0 : ℝ) (1 / 2),
      1 - guessingProbability (signalBlocks (priors e) (fun _ ↦ mixedQubit)) = e ∧
      0 < deficit e ∧ deficit e ≤ e ∧
      IsLeast ((traceDistance (record (priors e) mixedQubit)) '' positiveEqualityRecords) (1 / 2) :=
  ⟨deficit_tendsto_zero, fun _ he ↦ ⟨common_error he mixed_density, (deficit_bounds he).1,
    (deficit_bounds he).2, nearest_positive_equality he⟩⟩

end Papers.arxiv_2611_30220.MixedQubit
