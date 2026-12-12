/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CalibratedPinching
public import Papers.arxiv_2611_30220.PosteriorRefinement

/-! # Posterior comparison for a fixed ancillary state (Proposition 25) -/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Ancilla

open Matrix Set ClassicalCurve Measurement Pinching Quadratic Representations
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

variable {X B C Y : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype Y]

omit [Fintype X] [DecidableEq X] [DecidableEq B] in
private theorem labelMass_convex_sum (w : Y → ℝ) (H : Y → Matrix (X × B) (X × B) ℂ) :
    (∑ y, w y • labelMass (H y)) = labelMass (∑ y, w y • H y) := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, labelMass, Matrix.sum_apply,
    Matrix.smul_apply, Complex.re_sum, Complex.smul_re, Finset.mul_sum]
  exact Finset.sum_comm

/-- Spectral refinement bounds the calibrated pinching gap of a normalized Gram matrix
by f_ν of its label masses. -/
theorem calibrated_gap_le_labelMass (ν : Matrix C C ℂ)
    (hν : ν.PosSemidef) (htrν : ν.trace = 1) (G : Matrix (X × B) (X × B) ℂ)
    (hG : G.PosSemidef) (htr : G.trace = 1) (i₀ : X × (B × C)) :
    calibratedGap ν G ≤ calibratedSubentropy ν (labelMass G) := by
  obtain ⟨w, hw, hs, v, hv, hmix, _⟩ := spectral_refinement G hG htr i₀.1
  let R := fun j ↦ projector (v j)
  have hR (j) : (R j).PosSemidef ∧ (R j).trace = 1 := by
    refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
    change (∑ a, v j a * star (v j a)) = 1
    simpa only [amplitude, dotProduct, Pi.star_apply, mul_comm] using hv j
  have hp (j) : labelMass (R j) ∈ Set.range (simplexCoordinates X) := by
    apply mem_simplexWeights.mpr
    refine ⟨labelMass_nonneg _ (hR j).1, ?_⟩
    rw [sum_labelMass, mass, (hR j).2, Complex.one_re]
  have hg := (calibrated_gap_laws ν hν htrν i₀).1.map_sum_le (t := Finset.univ) (w := w) (p := R)
    (fun j _ ↦ hw j) hs (fun j _ ↦ hR j)
  have hf := (calibratedSubentropy_strictConcave ν hν htrν).concaveOn.le_map_sum
    (t := Finset.univ) (w := w) (p := fun j ↦ labelMass (R j))
    (fun j _ ↦ hw j) hs (fun j _ ↦ hp j)
  have he : (∑ j, w j • R j) = G := hmix.symm
  rw [he] at hg
  rw [labelMass_convex_sum, he] at hf
  refine hg.trans (le_trans (le_of_eq ?_) hf)
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (w j • ·) (calibrated_gap_projector ν hν (v j) (hv j))

open scoped Classical in
/-- A finite decomposition into positive Gram pieces gives an average of f_ν over the
normalized, positive-mass outcomes. Zero-mass pieces vanish as matrices. -/
theorem calibrated_gap_le_outcome_average (ν : Matrix C C ℂ)
    (hν : ν.PosSemidef) (htrν : ν.trace = 1) (G : Y → Matrix (X × B) (X × B) ℂ)
    (hG : ∀ y, (G y).PosSemidef) (ht : (∑ y, G y).trace = 1) (i₀ : X × (B × C)) :
    calibratedGap ν (∑ y, G y) ≤
      ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < mass (G y)),
        mass (G y) * calibratedSubentropy ν (labelPosterior (G y)) := by
  classical
  let P := Finset.univ.filter (fun y ↦ 0 < mass (G y))
  let q y := mass (G y)
  let H y := (q y)⁻¹ • G y
  have hpos {y} (hy : y ∈ P) : 0 < q y := (Finset.mem_filter.mp hy).2
  have hzero {y} (hy : y ∉ P) : q y = 0 := by
    have hn : ¬ 0 < mass (G y) := fun h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact le_antisymm (le_of_not_gt hn) (mass_nonneg _ (hG y))
  have hs : ∑ y ∈ P, q y = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ P) (fun y _ hy ↦ hzero hy)]
    simp only [q, mass, ← Complex.re_sum, ← Matrix.trace_sum, ht, Complex.one_re]
  have hH (y) (hy : y ∈ P) : (H y).PosSemidef ∧ (H y).trace = 1 := by
    refine ⟨(hG y).smul (inv_nonneg.mpr (hpos hy).le), ?_⟩
    rw [show H y = (q y)⁻¹ • G y from rfl, trace_smul, psd_trace_eq_real_mass _ (hG y)]
    change (q y)⁻¹ • ((q y : ℝ) : ℂ) = 1
    simp [(hpos hy).ne']
  have hmix : ∑ y ∈ P, q y • H y = ∑ y, G y := by
    calc
      _ = ∑ y ∈ P, G y := Finset.sum_congr rfl (fun y hy ↦ by
        simp only [H, smul_smul, mul_inv_cancel₀ (hpos hy).ne', one_smul])
      _ = _ := Finset.sum_subset (Finset.subset_univ P) (fun y _ hy ↦
        psd_eq_zero_of_mass_zero _ (hG y) (hzero hy))
  have hg := (calibrated_gap_laws ν hν htrν i₀).1.map_sum_le (t := P) (w := q) (p := H)
    (fun _ hy ↦ (hpos hy).le) hs hH
  rw [hmix] at hg
  apply hg.trans
  apply Finset.sum_le_sum
  intro y hy
  have hlabels : labelMass (H y) = labelPosterior (G y) := by
    funext x
    rw [show H y = (q y)⁻¹ • G y from rfl, labelMass_smul]
    simp only [q, labelPosterior, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hlabels ▸ calibrated_gap_le_labelMass ν hν htrν (H y)
    (hH y hy).1 (hH y hy).2 i₀) (hpos hy).le

open scoped Classical in
/-- Every POVM on the original system bounds the extended conditional subentropy by
the average calibrated subentropy of its positive-probability posteriors. -/
theorem ancilla_measurement_posterior_comparison (A : X → Matrix B B ℂ)
    (hA : ∀ x, (A x).PosSemidef) (htr : (∑ x, A x).trace = 1)
    (ν : Matrix C C ℂ) (hν : ν.PosSemidef) (htrν : ν.trace = 1)
    (F : Y → Matrix B B ℂ) (hF : QuantumCounterexample.IsPOVM F) :
    0 ≤ conditionalQ (fun x ↦ A x ⊗ₖ ν) ∧ conditionalQ (fun x ↦ A x ⊗ₖ ν) ≤
      ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < outcome A (F y)),
        outcome A (F y) * calibratedSubentropy ν (posterior A (F y)) := by
  classical
  have hnX : Nonempty X := by
    by_contra! he
    have : IsEmpty X := he
    simp at htr
  have hnB : Nonempty B := by
    by_contra! he
    have : IsEmpty B := he
    simp [Matrix.trace] at htr
  have hnC : Nonempty C := by
    by_contra! he
    have : IsEmpty C := he
    simp [Matrix.trace] at htrν
  let i₀ := (Classical.choice hnX, Classical.choice hnB, Classical.choice hnC)
  let G y := effectGram A (F y)
  have hg : ∑ y, G y = (rowRoot A).conjTranspose * rowRoot A := by
    simp only [G, effectGram, ← Matrix.sum_mul, ← Matrix.mul_sum, hF.2, Matrix.mul_one]
  have ht : ((rowRoot A).conjTranspose * rowRoot A).trace = 1 := by
    rw [Matrix.trace_mul_comm, row_average A hA, htr]
  rw [conditional_product_eq_calibratedGap A hA ν hν]
  refine ⟨(calibrated_gap_laws ν hν htrν i₀).2 _
    (Matrix.posSemidef_conjTranspose_mul_self _) ht, ?_⟩
  have h := calibrated_gap_le_outcome_average ν hν htrν G
    (fun y ↦ (hF.1 y).conjTranspose_mul_mul_same _) (hg.symm ▸ ht) i₀
  rw [hg] at h
  simpa only [G, posterior_effect A hA, mass_effect A hA] using h

end Papers.arxiv_2611_30220.Ancilla
