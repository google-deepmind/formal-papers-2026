/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleSampleScaling
public import Papers.arxiv_2612_50207.OracleTieScaling
public import Papers.arxiv_2612_50207.OraclePositiveRoot
public import Papers.arxiv_2612_50207.OracleRidgeScaling
import Mathlib.Tactic

/-! # Almost sure simplicity of the leading Gaussian ridge root -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory Filter

/-- For a fixed positive penalty pair the two largest signed roots are strictly
ordered almost surely. This holds at every orientation and for either centering.
The probability-one set may depend on the penalties. -/
theorem sphericalSamplingKernel_ae_ridge_gap_pos (n p q : ℕ) (ρ : ℝ) (hρ : |ρ| < 1)
    (hn : 2 ≤ n) (θ : SphericalParameters p q) (c : Bool) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    ∀ᵐ d ∂sphericalSamplingKernel n p q ρ θ,
      0 < leadingRidgeGap (by simp; omega : 2 ≤ Fintype.card (Fin (p+1) ⊕ Fin (q+1))) x y
        (empiricalGram (fun i ↦ (sphericalAnalysisSample c d i).ofLp)) := by
  let I := Fin (p+1) ⊕ Fin (q+1)
  have dim : 2 ≤ Fintype.card I := by simp [I]; omega
  let S := fun d : SphericalSample n p q ↦ empiricalGram (fun i ↦ (sphericalAnalysisSample c d i).ofLp)
  let k := (0 : Fin 2).castLE dim
  let l := (1 : Fin 2).castLE dim
  have hS : Measurable S := by
    have hh : Continuous (fun d : SphericalSample n p q ↦ empiricalGram (fun i ↦ (d i).ofLp)) := by
      apply continuous_matrix
      intro a b
      change Continuous (fun d : SphericalSample n p q ↦ (n : ℝ)⁻¹ * ∑ i, d i a * d i b)
      fun_prop
    exact hh.measurable.comp (measurable_sphericalAnalysisSample n p q c)
  let E := fun j : I ↦ {d | OracleCoordinateTie (S d) x y j dim}
  have hnull (j : I) : sphericalSamplingKernel n p q ρ θ (E j) = 0 := by
    apply sphericalSamplingKernel_null_of_unique_scale n p q ρ hρ θ j (E j)
    · have hk := (measurable_selectedRidgeRoot x y k).comp hS
      have hl := (measurable_selectedRidgeRoot x y l).comp hS
      have hv := (measurable_pi_apply j).comp ((measurable_selectedRidgeDirection x y k).comp hS)
      exact (measurableSet_lt measurable_const hk).inter
        ((measurableSet_eq_fun hl hk).inter (measurableSet_eq_fun hv measurable_const).compl)
    · intro d s t hs hst
      have ht (r : ℝ) : S (sphericalScaleColumn j r d) =
          (oracleCoordinateScale j r)ᵀ * S d * oracleCoordinateScale j r :=
        sphericalScaleColumn_analysis_gram j r c d
      change ¬ (OracleCoordinateTie (S (sphericalScaleColumn j s d)) x y j dim ∧
        OracleCoordinateTie (S (sphericalScaleColumn j t d)) x y j dim)
      rw [ht s, ht t]
      exact oracleCoordinateTie_incompatible (S d) (empiricalGram_posSemidef _) hx hy hs hst j dim
  have hnontie : ∀ᵐ d ∂sphericalSamplingKernel n p q ρ θ, ∀ j, d ∉ E j := by
    apply ae_all_iff.mpr
    intro j
    exact measure_eq_zero_iff_ae_notMem.mp (hnull j)
  filter_upwards [hnontie, sphericalSamplingKernel_ae_leadingRidgeRoot_pos n p q ρ hρ hn θ c]
    with d hnone hpos
  obtain ⟨F,hr,hv⟩ := selectedRidgeBasis_spec (S d) (empiricalGram_posSemidef _) hx hy
  have hle : F.root l ≤ F.root k := F.decreasing (show k ≤ l from Nat.zero_le _)
  change 0 < selectedRidgeRoot x y k (S d) - selectedRidgeRoot x y l (S d)
  rw [← hr k, ← hr l, sub_pos]
  apply lt_of_le_of_ne hle
  intro he
  have hw := F.basis.ne_zero k
  obtain ⟨j,hj⟩ : ∃ j, F.basis k j ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  apply hnone j
  exact ⟨hpos x y hx hy, (hr l).symm.trans (he.trans (hr k)), (hv k ▸ hj)⟩

end Papers.arxiv_2612_50207
