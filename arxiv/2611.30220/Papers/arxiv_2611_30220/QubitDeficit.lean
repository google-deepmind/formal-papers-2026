/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.Subadditivity
import Papers.arxiv_2611_30220.FourCell
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The subadditivity deficit for two qubits

Corollary 21 of arXiv:2611.30220v1. In marginal eigenbases the quantitative four-cell
inequality gives an exponential lower bound for the determinant integrand. Integration gives
the coefficient one third. The scalar estimate and the proof adapt the author's Lean companion.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Representations

open Matrix MeasureTheory Set DeterminantComparison ClassicalSSA
open scoped BigOperators ComplexOrder

private theorem det_qubit_spectrum {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    A.det.re = hA.eigenvalues 0 * hA.eigenvalues 1 := by
  rw [hA.det_eq_prod_eigenvalues, Fin.prod_univ_two]
  change (((hA.eigenvalues 0 : ℂ) * (hA.eigenvalues 1 : ℂ))).re = _
  simp

private theorem qubit_det_cases {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A.PosSemidef)
    (ht : A.trace = 1) : 0 ≤ A.det.re ∧ (A.det.re = 0 ↔ A.rank = 1) := by
  classical
  let w := h.isHermitian.eigenvalues
  obtain ⟨hw, hs⟩ := spectral_prob h ht
  change ∑ i, w i = 1 at hs
  rw [Fin.sum_univ_two] at hs
  rw [det_qubit_spectrum h.isHermitian, h.isHermitian.rank_eq_card_non_zero_eigs]
  refine ⟨mul_nonneg (hw 0) (hw 1), ?_⟩
  change w 0 * w 1 = 0 ↔ Fintype.card {i // w i ≠ 0} = 1
  rw [Fintype.card_subtype, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  by_cases h0 : w 0 = 0
  · have h1 : w 1 ≠ 0 := by linarith
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1]
  · by_cases h1 : w 1 = 0 <;> simp [Finset.filter_insert, Finset.filter_singleton, h0, h1]

private theorem kernel_two (t : ℝ) (w : Fin 2 → ℝ) :
    kernel t w = 1 / ((1 + w 0 * t) * (1 + w 1 * t)) := by
  simp [kernel, factor, Fin.prod_univ_two, one_div]

private theorem qubit_determinant_gap (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hM : M.PosSemidef) (htr : M.trace = 1) {t : ℝ} (ht : 0 ≤ t) :
    (partialTraceRight M).det.re * (partialTraceLeft M).det.re * t ^ 2 * Real.exp (-(3 * t)) ≤
      reciprocalDet t M + 1 / (1 + t) - reciprocalDet t (partialTraceRight M) -
      reciprocalDet t (partialTraceLeft M) := by
  let hA := (partialTraceRight_posSemidef hM).isHermitian
  let hB := (partialTraceLeft_posSemidef hM).isHermitian
  let a := hA.eigenvalues
  let b := hB.eigenvalues
  obtain ⟨K, hK, _, hr, hc, hdet⟩ := marginal_eigenbasis_determinants M hM
  let p (i j : Fin 2) := (K (i,j) (i,j)).re
  have hp (i j) : 0 ≤ p i j := (RCLike.nonneg_iff.mp (hK.diag_nonneg (i := (i,j)))).1
  have hr' (i) : p i 0 + p i 1 = a i := by
    simpa [p, a, hA, partialTraceRight, Complex.re_sum, Fin.sum_univ_two] using
      congrArg (fun N ↦ (N i i).re) hr
  have hc' (j) : p 0 j + p 1 j = b j := by
    simpa [p, b, hB, partialTraceLeft, Complex.re_sum, Fin.sum_univ_two] using
      congrArg (fun N ↦ (N j j).re) hc
  have hs : a 0 + a 1 = 1 := by
    simpa only [Fin.sum_univ_two] using (spectral_prob (partialTraceRight_posSemidef hM)
      ((trace_partialTraceRight M).trans htr)).2
  have h := FourCell.four_cell_exponential_bound (p 0 0) (p 0 1) (p 1 0) (p 1 1) t
    (hp _ _) (hp _ _) (hp _ _) (hp _ _) (by linarith only [hr' 0, hr' 1, hs]) ht
  rw [hr' 0, hr' 1, hc' 0, hc' 1] at h
  have hk : kernel t (fun i ↦ (K i i).re) =
      1 / ((1+p 0 0*t)*(1+p 0 1*t)*(1+p 1 0*t)*(1+p 1 1*t)) := by
    simp [kernel, factor, Fintype.prod_prod_type, Fin.prod_univ_two, p, one_div, mul_assoc]
  rw [← hk, ← kernel_two t a, ← kernel_two t b] at h
  have hdiag := (diagonal_kernel_le_reciprocalDet hK ht).trans_eq (hdet t)
  rw [det_qubit_spectrum hA, det_qubit_spectrum hB, reciprocalDet_spectral hA,
    reciprocalDet_spectral hB]
  change (a 0 * a 1) * (b 0 * b 1) * t^2 * Real.exp (-(3*t)) ≤
    reciprocalDet t M + 1/(1+t) - kernel t a - kernel t b
  linarith only [h, hdiag]

/-- Corollary 21. The two-qubit deficit is at least the product of the marginal determinants
divided by three. The bound is positive exactly when both marginals are mixed. If either is
pure, both the bound and the deficit vanish. -/
theorem two_qubit_subadditivity_deficit (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hM : M.PosSemidef) (htr : M.trace = 1) :
    let A := partialTraceRight M
    let B := partialTraceLeft M
    let bound := A.det.re * B.det.re / 3
    let deficit := matrixSubentropy A + matrixSubentropy B - matrixSubentropy M
    bound ≤ deficit ∧ (0 < bound ↔ A.rank ≠ 1 ∧ B.rank ≠ 1) ∧
      (A.rank = 1 ∨ B.rank = 1 → bound = 0 ∧ deficit = 0) := by
  let A := partialTraceRight M
  let B := partialTraceLeft M
  let m := A.det.re * B.det.re
  let f (t : ℝ) := Real.exp (-(3*t))
  have ha := partialTraceRight_posSemidef hM
  have hb := partialTraceLeft_posSemidef hM
  have hta := (trace_partialTraceRight M).trans htr
  have htb := (trace_partialTraceLeft M).trans htr
  have hI : IntegrableOn f (Ioi 0) := by
    simpa [f, neg_mul] using integrableOn_exp_mul_Ioi (a := (-3 : ℝ)) (by norm_num) 0
  have hval : (∫ t in Ioi 0, f t) = 1/3 := by
    simpa [f, neg_mul] using integral_exp_mul_Ioi (a := (-3 : ℝ)) (by norm_num) 0
  obtain ⟨hi, hq⟩ := reciprocal_determinant_integral M hM htr
  obtain ⟨hiA, hqA⟩ := reciprocal_determinant_integral A ha hta
  obtain ⟨hiB, hqB⟩ := reciprocal_determinant_integral B hb htb
  have hpoint (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : m * f t ≤
      determinantIntegrand A t + determinantIntegrand B t - determinantIntegrand M t := by
    have h := qubit_determinant_gap M hM htr ht.le
    have he : determinantIntegrand A t + determinantIntegrand B t - determinantIntegrand M t =
        (reciprocalDet t M + 1/(1+t) - reciprocalDet t A - reciprocalDet t B) / t^2 := by
      simp only [determinantIntegrand, reciprocalDet, div_eq_mul_inv]
      ring
    rw [he, le_div_iff₀ (sq_pos_of_pos ht)]
    change A.det.re * B.det.re * Real.exp (-(3*t)) * t^2 ≤ _
    simpa only [mul_right_comm (A.det.re * B.det.re)] using h
  have hle := setIntegral_mono_on (hI.const_mul m) ((hiA.add hiB).sub hi) measurableSet_Ioi hpoint
  simp only [Pi.add_apply, Pi.sub_apply] at hle
  rw [integral_const_mul, hval,
    integral_sub (f := fun t ↦ determinantIntegrand A t + determinantIntegrand B t)
      (hiA.add hiB) hi, integral_add hiA hiB, ← hqA, ← hqB, ← hq] at hle
  dsimp only
  refine ⟨by simpa only [m, A, B, div_eq_mul_inv, one_mul] using hle, ?_, ?_⟩
  · obtain ⟨ha', ha0⟩ := qubit_det_cases ha hta
    obtain ⟨hb', hb0⟩ := qubit_det_cases hb htb
    simp only [div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 3), ne_eq, ← ha0, ← hb0]
    exact ⟨fun h ↦ ⟨fun hz ↦ by simp [hz] at h, fun hz ↦ by simp [hz] at h⟩,
      fun ⟨a, b⟩ ↦ mul_pos (lt_of_le_of_ne ha' (Ne.symm a)) (lt_of_le_of_ne hb' (Ne.symm b))⟩
  · intro hp
    refine ⟨?_, sub_eq_zero.mpr ((subadditivity_with_equality M hM htr).2.mpr hp).symm⟩
    rcases hp with ha1 | hb1
    · simp [(qubit_det_cases ha hta).2.mpr ha1]
    · simp [(qubit_det_cases hb htb).2.mpr hb1]

end Papers.arxiv_2611_30220.Representations
