/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.AncillaBlocks
public import Papers.arxiv_2611_30220.AncillaSpatialSign
public import Papers.arxiv_2611_30220.CQPathBound
public import Papers.arxiv_2611_30220.OptimalContinuity
public import Papers.arxiv_2611_30220.AncillaRegroup

/-! Corollary 16: continuity after adjoining an independent maximally mixed ancilla. -/
public section
noncomputable section
open Matrix Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
namespace Papers.arxiv_2611_30220.ConditionalContinuity
open Papers.arxiv_2611_30220.MixedQubit (traceDistance)

variable {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

omit [DecidableEq X] in
/-- Along the entire extended CQ segment the integral of the marginal coefficient is at
most the reciprocal ancilla dimension. The original endpoint marginals may differ. -/
theorem maximallyMixed_ancilla_pathWeight_le (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (A B : X → Matrix D D ℂ) (ha : ∀ x, (A x).PosSemidef) (hb : ∀ x, (B x).PosSemidef)
    (hta : (∑ x, A x).trace = 1) (htb : (∑ x, B x).trace = 1) :
    let u := uniformMatrix C
    (∫ s in (0 : ℝ)..1, ‖spatialSign (∑ x,
      blockSegment (ancillaBlocks u A) (ancillaBlocks u B) s x)‖)
      ≤ 1 / (Fintype.card C : ℝ) := by
  let u := uniformMatrix C
  let f (s : ℝ) := ‖spatialSign (∑ x, blockSegment (ancillaBlocks u A) (ancillaBlocks u B) s x)‖
  have h (s : ℝ) (hs : s ∈ Icc 0 1) : f s ≤ 1 / (Fintype.card C : ℝ) := by
    dsimp only [f]
    rw [ancilla_segment_marginal]
    apply spatialSign_norm_tensor_maximallyMixed C
    · exact (Finset.sum_nonneg fun x _ ↦ (blockSegment_posSemidef A B ha hb hs x).nonneg).posSemidef
    · exact blockSegment_trace A B s hta htb
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := f)
    (C := 1 / (Fintype.card C : ℝ)) (by
      intro s hs
      rw [uIoc_of_le zero_le_one] at hs
      simpa only [f, norm_norm] using h s (Ioc_subset_Icc_self hs))
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, sub_zero, abs_one,
    mul_one] using hi)

/-- Corollary 16. Independent maximally mixed extension preserves joint trace distance
and bounds the change in conditional subentropy by the original distance divided by k. -/
theorem cq_maximallyMixed_ancilla_continuity (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (A B : X → Matrix D D ℂ) (ha : ∀ x, (A x).PosSemidef) (hb : ∀ x, (B x).PosSemidef)
    (hta : (∑ x, A x).trace = 1) (htb : (∑ x, B x).trace = 1) :
    let u := uniformMatrix C
    let A' := ancillaBlocks u A
    let B' := ancillaBlocks u B
    let d := traceDistance (blockDiagonal A) (blockDiagonal B)
    traceDistance (blockDiagonal A') (blockDiagonal B') = d ∧
      |blockConditionalQ B' - blockConditionalQ A'| ≤ d / (Fintype.card C : ℝ) := by
  let u := uniformMatrix C
  let A' := ancillaBlocks u A
  let B' := ancillaBlocks u B
  obtain ⟨hu, htu⟩ := uniformMatrix_density C
  have ha' := ancillaBlocks_posSemidef u A hu ha
  have hb' := ancillaBlocks_posSemidef u B hu hb
  have hta' := ancillaBlocks_trace u A htu hta
  have htb' := ancillaBlocks_trace u B htu htb
  have hd : traceDistance (blockDiagonal A') (blockDiagonal B') =
      traceDistance (blockDiagonal A) (blockDiagonal B) :=
        traceDistance_ancilla_regroup u hu htu A B
  refine ⟨hd, ?_⟩
  have hw := (cq_path_bound A' B' ha' hb' hta' htb').1
  change |blockConditionalQ B' - blockConditionalQ A'| ≤
    traceDistance (blockDiagonal A') (blockDiagonal B') * _ at hw
  rw [show traceDistance (blockDiagonal A') (blockDiagonal B') = _ from hd] at hw
  have hweight := maximallyMixed_ancilla_pathWeight_le C A B ha hb hta htb
  have hnonneg := SpectralContinuity.distance_nonneg (blockDiagonal A) (blockDiagonal B)
  exact hw.trans (by simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left hweight hnonneg)

end Papers.arxiv_2611_30220.ConditionalContinuity
