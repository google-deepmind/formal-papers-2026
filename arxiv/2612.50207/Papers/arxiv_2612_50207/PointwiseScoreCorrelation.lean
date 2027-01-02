/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PointwiseScoreCovariance
public import Papers.arxiv_2612_50207.FittedScoreVarianceBounds
public import Papers.arxiv_2612_50207.CovarianceConsistency
import Mathlib.Tactic

/-! # Pointwise consistency of the reported squared correlation at a separated root -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "Rows" => Fin n → EuclideanSpace ℝ I
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Z[" r "]" => viewData (observationColumns r) id

/-- The squared correlation reported in (estimator), with zero returned for a zero root
or a nonpositive estimated variance. -/
noncomputable def traceCorrectedScoreCorrSq (dim : 2 ≤ N) (x y : ℝ) (r : Rows) : ℝ :=
  let H := traceCorrectedScoreCovariance dim x y r
  let s := selectedRidgeRoot x y ((0 : Fin 2).castLE dim) (empiricalGram Z[r])
  if 0 < s ∧ 0 < H 0 0 ∧ 0 < H 1 1 then covarianceCorrSq H else 0

theorem measurable_traceCorrectedScoreCorrSq (dim : 2 ≤ N) (x y : ℝ) :
    Measurable (traceCorrectedScoreCorrSq (n := n) dim x y) := by
  let H := traceCorrectedScoreCovariance (n := n) dim x y
  have hH : Measurable H := measurable_traceCorrectedScoreCovariance dim x y
  have hm (k l : Fin 2) : Measurable (fun r ↦ H r k l) :=
    (measurable_pi_apply l).comp ((measurable_pi_apply k).comp hH)
  have hs : Measurable (fun r : Rows ↦ selectedRidgeRoot x y ((0 : Fin 2).castLE dim)
      (empiricalGram Z[r])) := by
    apply (measurable_selectedRidgeRoot x y ((0 : Fin 2).castLE dim)).comp
    apply measurable_jointGram.comp
    unfold observationColumns
    fun_prop
  change Measurable (fun r ↦ if 0 < selectedRidgeRoot x y ((0 : Fin 2).castLE dim)
      (empiricalGram Z[r]) ∧ 0 < H r 0 0 ∧ 0 < H r 1 1 then covarianceCorrSq (H r) else 0)
  apply Measurable.ite
    ((measurableSet_lt measurable_const hs).inter ((measurableSet_lt measurable_const (hm 0 0)).inter
      (measurableSet_lt measurable_const (hm 1 1)))) _ measurable_const
  exact ((hm 0 1).pow_const 2).div ((hm 0 0).mul (hm 1 1))

private theorem pointwise_ratio_tail {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (A H : ∀ n, Ω n → Two) (s : ∀ n, Ω n → ℝ) {v : ℝ} (hv : 0 < v) (B : ℝ)
    (hgood : Tendsto (fun n ↦ (P n).real {ω | B < ‖A n ω‖ ∨ A n ω 0 0 < v ∨ A n ω 1 1 < v ∨
      ¬ 0 < s n ω}) atTop (𝓝 0))
    (hc : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ < ‖H n ω - A n ω‖})
      atTop (𝓝 0)) :
    ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ (P n).real {ω |
      let Q := if 0 < s n ω ∧ 0 < H n ω 0 0 ∧ 0 < H n ω 1 1 then covarianceCorrSq (H n ω) else 0
      t < |Q - covarianceCorrSq (A n ω)|}) atTop (𝓝 0) := by
  intro t ht
  obtain ⟨δ,hδ,hstab⟩ := covarianceCorrSq_stability hv B ht
  have hlim := hgood.add (hc (δ/2) (half_pos hδ))
  rw [add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact .of_forall fun _ ↦ measureReal_nonneg
  apply Filter.Eventually.of_forall
  intro n
  refine (measureReal_mono ?_).trans (measureReal_union_le
    (μ := P n) {ω | B < ‖A n ω‖ ∨ A n ω 0 0 < v ∨ A n ω 1 1 < v ∨ ¬ 0 < s n ω}
      {ω | δ/2 < ‖H n ω - A n ω‖})
  intro ω h
  by_contra hbad
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hbad
  rcases hbad with ⟨hG,hclose⟩
  obtain ⟨hB,hv₁,hv₂,hs⟩ := hG
  obtain ⟨h₁,h₂,hQ⟩ := hstab (A n ω) (H n ω) hB hv₁ hv₂ (hclose.trans_lt (half_lt_self hδ))
  have hp : 0 < s n ω ∧ 0 < H n ω 0 0 ∧ 0 < H n ω 1 1 :=
    ⟨by order, (half_pos hv).trans h₁, (half_pos hv).trans h₂⟩
  change t < |(if 0 < s n ω ∧ 0 < H n ω 0 0 ∧ 0 < H n ω 1 1 then covarianceCorrSq (H n ω)
    else 0) - covarianceCorrSq (A n ω)| at h
  rw [ite_eq_left hp] at h
  exact hQ.not_gt h

variable {pDim qDim : ℕ → ℕ} {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
local notation "Idx" n => Fin (pDim n) ⊕ Fin (qDim n)

/-- For known means at a deterministic penalty pair, the reported squared correlation
consistently estimates the population squared correlation of the fitted directions. -/
theorem gaussian_traceCorrectedScoreCorrSq_consistent
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ L g D : ℝ}
    (hx : ∀ n, x n ∈ Icc ℓ L) (hy : ∀ n, y n ∈ Icc ℓ L) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω |
      g ≤ leadingRidgeGap (dim n) (x n) (y n) (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1))
    {m : ℝ} (hm : 0 < m) (hxx : ∀ n, ((S n).toBlocks₁₁-m • 1).PosSemidef)
    (hyy : ∀ n, ((S n).toBlocks₂₂-m • 1).PosSemidef) :
    ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ (P n).real {ω |
      let r := fun i ↦ R n i ω
      t < |traceCorrectedScoreCorrSq (dim n) (x n) (y n) r -
        covarianceCorrSq (fittedScorePopulation (S n) (dim n) (x n) (y n) r)|})
      atTop (𝓝 0) := by
  obtain ⟨v,hv,B,hbounds⟩ := gaussian_fittedScore_bad_tendsto_zero P R S hS hi hlaw
    dim x y hx hy hℓ hσ hM hg hD hd hgap hm hxx hyy
  let r n (ω : W n) := fun i ↦ R n i ω
  let A n (ω : W n) := fittedScorePopulation (S n) (dim n) (x n) (y n) (r n ω)
  let H n (ω : W n) := traceCorrectedScoreCovariance (dim n) (x n) (y n) (r n ω)
  let s n (ω : W n) := selectedRidgeRoot (x n) (y n) ((0 : Fin 2).castLE (dim n))
    (empiricalGram (rowData (R n) ω))
  exact pointwise_ratio_tail P A H s hv B hbounds (gaussian_traceCorrectedScoreCovariance_consistent
    P R S hS hi hlaw dim x y hx hy hℓ hσ hM hg hD hd hgap)

end Papers.arxiv_2612_50207
