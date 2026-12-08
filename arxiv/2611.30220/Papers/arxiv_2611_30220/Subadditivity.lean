/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.SubentropyIntegral
public import Papers.arxiv_2611_30220.PointwiseDeterminant
import Mathlib.Tactic.Linarith

/-!
# Subadditivity and its equality condition

The second proof of Theorem 2 in arXiv:2611.30220v1 integrates Proposition 17. The strict
integral comparison is adapted from the author's Lean companion.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Representations

open Matrix MeasureTheory Set DeterminantComparison
open scoped ComplexOrder

theorem integral_strict_mono_Ioi {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hfg : ∀ t ∈ Ioi (0 : ℝ), f t < g t) :
    (∫ t in Ioi (0 : ℝ), f t) < ∫ t in Ioi (0 : ℝ), g t := by
  have hlt : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), f t < g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hfg t ht
  have hle := hlt.mono (fun _ h ↦ h.le)
  apply lt_of_le_of_ne (integral_mono_ae hf hg hle)
  intro heq
  have he := (integral_eq_iff_of_ae_le hf hg hle).mp heq
  have hfalse : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), False := by
    filter_upwards [hlt, he] with t ht heq
    exact ht.ne heq
  have hz : volume.restrict (Ioi (0 : ℝ)) = 0 := by
    simpa only [Filter.eventually_false_iff_eq_bot, ae_eq_bot] using hfalse
  have hm := congrArg (fun μ : Measure ℝ ↦ μ (Ioc 1 2)) hz
  have hset : Ioc (1 : ℝ) 2 ∩ Ioi 0 = Ioc 1 2 := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    constructor
    · exact fun h ↦ h.1
    · intro h
      exact ⟨h, lt_trans zero_lt_one h.1⟩
  norm_num [Measure.restrict_apply, measurableSet_Ioc, hset] at hm

/-- Theorem 2. Subentropy is subadditive, with equality exactly when a marginal has rank one. -/
theorem subadditivity_with_equality {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (M : Matrix (I × J) (I × J) ℂ) (hM : M.PosSemidef)
    (htr : M.trace = 1) :
    matrixSubentropy M ≤ matrixSubentropy (partialTraceRight M) +
      matrixSubentropy (partialTraceLeft M) ∧
    (matrixSubentropy M = matrixSubentropy (partialTraceRight M) +
      matrixSubentropy (partialTraceLeft M) ↔
      (partialTraceRight M).rank = 1 ∨ (partialTraceLeft M).rank = 1) := by
  let A := partialTraceRight M
  let B := partialTraceLeft M
  obtain ⟨hI, hQ⟩ := reciprocal_determinant_integral M hM htr
  obtain ⟨hIA, hQA⟩ := reciprocal_determinant_integral A (partialTraceRight_posSemidef hM)
    ((trace_partialTraceRight M).trans htr)
  obtain ⟨hIB, hQB⟩ := reciprocal_determinant_integral B (partialTraceLeft_posSemidef hM)
    ((trace_partialTraceLeft M).trans htr)
  let f := determinantIntegrand M
  let g (t : ℝ) := determinantIntegrand A t + determinantIntegrand B t
  have hsum : matrixSubentropy A + matrixSubentropy B = ∫ t in Ioi (0 : ℝ), g t := by
    rw [hQA, hQB, ← integral_add hIA hIB]
  change matrixSubentropy M ≤ matrixSubentropy A + matrixSubentropy B ∧
    (matrixSubentropy M = matrixSubentropy A + matrixSubentropy B ↔ A.rank = 1 ∨ B.rank = 1)
  rw [hQ, hsum]
  have hgap (t : ℝ) : g t - f t =
      (reciprocalDet t M + 1 / (1 + t) - (reciprocalDet t A + reciprocalDet t B)) / t ^ 2 := by
    simp only [g, f, determinantIntegrand, reciprocalDet, div_eq_mul_inv]
    ring
  have hle (t : ℝ) (ht : 0 < t) : f t ≤ g t := by
    apply sub_nonneg.mp
    rw [hgap]
    exact div_nonneg (sub_nonneg.mpr (pointwise_determinant_comparison M hM htr ht.le).1)
      (sq_nonneg t)
  refine ⟨integral_mono_ae hI (hIA.add hIB)
    ((ae_restrict_mem measurableSet_Ioi).mono hle), ?_⟩
  constructor
  · intro heq
    by_contra! hm
    have hlt := integral_strict_mono_Ioi hI (hIA.add hIB) (fun t ht ↦ by
      change f t < g t
      apply sub_pos.mp
      rw [hgap]
      exact div_pos (sub_pos.mpr (pointwise_determinant_strict M hM htr ht hm.1 hm.2))
        (sq_pos_of_pos ht))
    exact hlt.ne heq
  · intro hp
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change f t = g t
    have he := (pointwise_determinant_comparison M hM htr ht.le).2.mpr (Or.inr hp)
    exact (sub_eq_zero.mp (by rw [hgap, he, sub_self, zero_div])).symm

end Papers.arxiv_2611_30220.Representations
