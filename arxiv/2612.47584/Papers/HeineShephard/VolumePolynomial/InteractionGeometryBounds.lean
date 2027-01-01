/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.VolumePolynomial.BalancedEdgeBody
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.PolygonCornerMeasures

namespace Papers.HeineShephard

@[expose] public section InteractionEdges

/-! # The actual product-edge construction

The four signed totals are bounded using the proved input widths. Four explicit
axis vectors complete those totals to one, and the erosion construction supplies
an actual compact convex body with this finite edge representation.
-/

noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators Pointwise

namespace VolumePolynomials.PlanarEdges

open PlanarExtrusion PlanarMixedForm PlanarCorner OAI.Paper092

/-- Edge contribution from two inputs whose horizontal components have the same strict sign. -/
def interactionEdge (b c : Plane) : Plane :=
  if 0 < b.1 * c.1 then (-|c.1| * b.2, |b.1| * c.2) else 0

/-- Total positive horizontal displacement. -/
def positiveX {ι : Type*} [Fintype ι] (e : ι → Plane) : ℝ := ∑ i, max (e i).1 0
/-- Total magnitude of the negative horizontal displacements. -/
def negativeX {ι : Type*} [Fintype ι] (e : ι → Plane) : ℝ := ∑ i, max (-(e i).1) 0
/-- Total positive vertical displacement. -/
def positiveY {ι : Type*} [Fintype ι] (e : ι → Plane) : ℝ := ∑ i, max (e i).2 0
/-- Total magnitude of the negative vertical displacements. -/
def negativeY {ι : Type*} [Fintype ι] (e : ι → Plane) : ℝ := ∑ i, max (-(e i).2) 0

theorem positiveX_nonnegative {ι : Type*} [Fintype ι] (e : ι → Plane) : 0 ≤ positiveX e :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)
theorem negativeX_nonnegative {ι : Type*} [Fintype ι] (e : ι → Plane) : 0 ≤ negativeX e :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)
theorem positiveY_nonnegative {ι : Type*} [Fintype ι] (e : ι → Plane) : 0 ≤ positiveY e :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)
theorem negativeY_nonnegative {ι : Type*} [Fintype ι] (e : ι → Plane) : 0 ≤ negativeY e :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)

theorem max_mul_nonnegative (a x : ℝ) (ha : 0 ≤ a) :
    max (a * x) 0 = a * max x 0 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left (mul_nonneg ha hx), max_eq_left hx]
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha hx), max_eq_right hx, mul_zero]

theorem matching_abs_sum_le {ι : Type*} [Fintype ι] (f : ι → Plane)
    {w : ℝ} (hp : positiveX f = w) (hn : negativeX f = w) (hw : 0 ≤ w) (x : ℝ) :
    (∑ i, if 0 < x * (f i).1 then |(f i).1| else 0) ≤ w := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have he (i : ι) : (if 0 < x * (f i).1 then |(f i).1| else 0) = max (-(f i).1) 0 := by
      by_cases hy : (f i).1 < 0
      · rw [ite_eq_left (mul_pos_of_neg_of_neg hx hy), abs_of_neg hy,
        max_eq_left (neg_pos.mpr hy).le]
      · have hy0 := le_of_not_gt hy
        rw [ite_eq_right (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hx.le hy0)),
          max_eq_right (neg_nonpos.mpr hy0)]
    simp_rw [he]
    exact hn.le
  · subst x
    simpa using hw
  · have he (i : ι) : (if 0 < x * (f i).1 then |(f i).1| else 0) = max (f i).1 0 := by
      by_cases hy : 0 < (f i).1
      · rw [ite_eq_left (mul_pos hx hy), abs_of_pos hy, max_eq_left hy.le]
      · have hy0 := le_of_not_gt hy
        rw [ite_eq_right (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hx.le hy0)),
          max_eq_right hy0]
    simp_rw [he]
    exact hp.le

theorem interactionEdge_positiveX (b c : Plane) :
    max (interactionEdge b c).1 0 =
      max (-b.2) 0 * (if 0 < b.1 * c.1 then |c.1| else 0) := by
  unfold interactionEdge
  split_ifs
  · change max (-|c.1| * b.2) 0 = _
    rw [show -|c.1| * b.2 = |c.1| * (-b.2) by ring,
      max_mul_nonnegative _ _ (abs_nonneg _)]
    ring
  · simp

theorem interactionEdge_negativeX (b c : Plane) :
    max (-(interactionEdge b c).1) 0 =
      max b.2 0 * (if 0 < b.1 * c.1 then |c.1| else 0) := by
  unfold interactionEdge
  split_ifs
  · change max (-(-|c.1| * b.2)) 0 = _
    rw [show -(-|c.1| * b.2) = |c.1| * b.2 by ring,
      max_mul_nonnegative _ _ (abs_nonneg _)]
    ring
  · simp

theorem interactionEdge_positiveY (b c : Plane) :
    max (interactionEdge b c).2 0 =
      max c.2 0 * (if 0 < c.1 * b.1 then |b.1| else 0) := by
  unfold interactionEdge
  rw [mul_comm c.1 b.1]
  split_ifs
  · rw [max_mul_nonnegative _ _ (abs_nonneg _)]
    ring
  · simp

theorem interactionEdge_negativeY (b c : Plane) :
    max (-(interactionEdge b c).2) 0 =
      max (-c.2) 0 * (if 0 < c.1 * b.1 then |b.1| else 0) := by
  unfold interactionEdge
  rw [mul_comm c.1 b.1]
  split_ifs
  · change max (-(|b.1| * c.2)) 0 = _
    rw [show -(|b.1| * c.2) = |b.1| * (-c.2) by ring,
      max_mul_nonnegative _ _ (abs_nonneg _)]
    ring
  · simp

/-- Interaction edges indexed by pairs of input edge labels. -/
def productEdges {ι κ : Type*} (b : ι → Plane) (c : κ → Plane) : ι × κ → Plane :=
  fun i => interactionEdge (b i.1) (c i.2)

theorem productEdges_signed_totals_le_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B C : ConvexBody Plane} {b : ι → Plane} {c : κ → Plane}
    (hB : Represents B b) (hC : Represents C c)
    (hBw : width B = 1) (hBh : height B = 1)
    (hCw : width C = 1) (hCh : height C = 1) :
    positiveX (productEdges b c) ≤ 1 ∧ negativeX (productEdges b c) ≤ 1 ∧
      positiveY (productEdges b c) ≤ 1 ∧ negativeY (productEdges b c) ≤ 1 := by
  have hb := hB.signed_variation
  have hc := hC.signed_variation
  rw [hBw, hBh] at hb
  rw [hCw, hCh] at hc
  have hmatchB := matching_abs_sum_le b hb.1 hb.2.2.1 (by norm_num : (0 : ℝ) ≤ 1)
  have hmatchC := matching_abs_sum_le c hc.1 hc.2.2.1 (by norm_num : (0 : ℝ) ≤ 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [positiveX, productEdges, Fintype.sum_prod_type, interactionEdge_positiveX,
      ← Finset.mul_sum]
    calc
      _ ≤ ∑ i, max (-(b i).2) 0 * 1 := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hmatchC (b i).1) (le_max_right _ _))
      _ = 1 := by simpa only [mul_one] using hb.2.2.2
  · simp only [negativeX, productEdges, Fintype.sum_prod_type, interactionEdge_negativeX,
      ← Finset.mul_sum]
    calc
      _ ≤ ∑ i, max (b i).2 0 * 1 := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hmatchC (b i).1) (le_max_right _ _))
      _ = 1 := by simpa only [mul_one] using hb.2.1
  · simp only [positiveY, productEdges, Fintype.sum_prod_type, interactionEdge_positiveY]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    calc
      _ ≤ ∑ j, max (c j).2 0 * 1 := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (hmatchB (c j).1) (le_max_right _ _))
      _ = 1 := by simpa only [mul_one] using hc.2.1
  · simp only [negativeY, productEdges, Fintype.sum_prod_type, interactionEdge_negativeY]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    calc
      _ ≤ ∑ j, max (-(c j).2) 0 * 1 := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (hmatchB (c j).1) (le_max_right _ _))
      _ = 1 := by simpa only [mul_one] using hc.2.2.2

/-- Four axial corrections filling the deficits in the two coordinate directions. -/
def axisCompletion {ι : Type*} [Fintype ι] (e : ι → Plane) : Fin 4 → Plane :=
  ![(1 - positiveX e, 0), (negativeX e - 1, 0),
    (0, 1 - positiveY e), (0, negativeY e - 1)]

/-- Original edges together with the four axial corrections. -/
def completedEdges {ι : Type*} [Fintype ι] (e : ι → Plane) : ι ⊕ Fin 4 → Plane :=
  Sum.elim e (axisCompletion e)

theorem completedEdges_signed_totals {ι : Type*} [Fintype ι] (e : ι → Plane)
    (hpX : positiveX e ≤ 1) (hnX : negativeX e ≤ 1)
    (hpY : positiveY e ≤ 1) (hnY : negativeY e ≤ 1) :
    positiveX (completedEdges e) = 1 ∧ negativeX (completedEdges e) = 1 ∧
      positiveY (completedEdges e) = 1 ∧ negativeY (completedEdges e) = 1 := by
  have hpx : 0 ≤ 1 - positiveX e := sub_nonneg.mpr hpX
  have hnx : negativeX e - 1 ≤ 0 := sub_nonpos.mpr hnX
  have hpy : 0 ≤ 1 - positiveY e := sub_nonneg.mpr hpY
  have hny : negativeY e - 1 ≤ 0 := sub_nonpos.mpr hnY
  dsimp only [positiveX, negativeX, positiveY, negativeY] at *
  simp only [positiveX, negativeX, positiveY, negativeY, completedEdges,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, axisCompletion, Fin.sum_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero,
    max_eq_left hpx, max_eq_right hnx, max_eq_left hpy, max_eq_right hny,
    max_eq_right (neg_nonpos.mpr hpx), max_eq_left (neg_nonneg.mpr hnx),
    max_eq_right (neg_nonpos.mpr hpy), max_eq_left (neg_nonneg.mpr hny), neg_zero,
    max_self, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals linarith

theorem exists_productEdge_body {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B C : ConvexBody Plane} {b : ι → Plane} {c : κ → Plane}
    (hB : Represents B b) (hC : Represents C c)
    (hBw : width B = 1) (hBh : height B = 1)
    (hCw : width C = 1) (hCh : height C = 1) :
    ∃ Q : ConvexBody Plane, Represents Q (completedEdges (productEdges b c)) ∧
      width Q = 1 ∧ height Q = 1 := by
  obtain ⟨hpx, hnx, hpy, hny⟩ := productEdges_signed_totals_le_one hB hC hBw hBh hCw hCh
  obtain ⟨hpx', hnx', hpy', hny'⟩ := completedEdges_signed_totals (productEdges b c) hpx hnx hpy hny
  exact exists_body_of_balanced_edges (completedEdges (productEdges b c)) hpx' hnx' hpy' hny'

end VolumePolynomials.PlanarEdges

end
end InteractionEdges

@[expose] public section InteractionSpectralBound

/-! # The mixed Fourier interaction bound

Positivity of the squared Hilbert--Schmidt distance between the two Gram
matrices gives an arithmetic-mean bound. This proves the analytic estimate
used in the logarithmic gap bound without adding a spectral-decomposition hypothesis.
-/

open MeasureTheory Matrix
open scoped BigOperators

namespace VolumePolynomials

theorem gram_difference_trace_identity (F G : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixSecondTrace (F * Fᴴ - G * Gᴴ) =
      matrixFourthTrace F + matrixFourthTrace G - 2 * matrixSecondTrace (Fᴴ * G) := by
  simp [matrixSecondTrace, matrixFourthTrace, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im]
  ring

theorem mixed_matrix_trace_le_mean (F G : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixSecondTrace (Fᴴ * G) ≤ (matrixFourthTrace F + matrixFourthTrace G) / 2 := by
  have h := matrixSecondTrace_nonneg (F * Fᴴ - G * Gᴴ)
  rw [gram_difference_trace_identity] at h
  linarith

/-- Spectral integral of the second trace of the adjoint of
the first Fourier matrix times the second. -/
noncomputable def slopeInteractionMoment
    (ρ σ : Matrix (Fin 2) (Fin 2) (Measure ℝ)) : ℝ :=
  ∫ ξ : ℝ, matrixSecondTrace ((slopeFourierMatrix ρ ξ)ᴴ * slopeFourierMatrix σ ξ)
    ∂cornerSpectralMeasure

theorem integrable_slopeInteractionTrace
    (ρ σ : Matrix (Fin 2) (Fin 2) (Measure ℝ))
    [∀ i j, IsFiniteMeasure (ρ i j)] [∀ i j, IsFiniteMeasure (σ i j)]
    (hρ : IsAdmissibleSlopeMatrix ρ) (hσ : IsAdmissibleSlopeMatrix σ) :
    Integrable (fun ξ : ℝ =>
      matrixSecondTrace ((slopeFourierMatrix ρ ξ)ᴴ * slopeFourierMatrix σ ξ))
      cornerSpectralMeasure := by
  apply (((integrable_slopeFourthTrace ρ hρ).add
    (integrable_slopeFourthTrace σ hσ)).div_const 2).mono' ?_ ?_
  · simp only [matrixSecondTrace_eq_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, slopeFourierMatrix, ← Complex.sq_norm]
    fun_prop
  · exact Filter.Eventually.of_forall fun ξ => by
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (matrixSecondTrace_nonneg _)]
      exact mixed_matrix_trace_le_mean _ _

theorem slopeInteractionMoment_le_mean
    (ρ σ : Matrix (Fin 2) (Fin 2) (Measure ℝ))
    [∀ i j, IsFiniteMeasure (ρ i j)] [∀ i j, IsFiniteMeasure (σ i j)]
    (hρ : IsAdmissibleSlopeMatrix ρ) (hσ : IsAdmissibleSlopeMatrix σ) :
    slopeInteractionMoment ρ σ ≤ (slopeFourthMoment ρ + slopeFourthMoment σ) / 2 := by
  have h := integral_mono (integrable_slopeInteractionTrace ρ σ hρ hσ)
    (((integrable_slopeFourthTrace ρ hρ).add (integrable_slopeFourthTrace σ hσ)).div_const 2)
    (fun ξ => mixed_matrix_trace_le_mean (slopeFourierMatrix ρ ξ) (slopeFourierMatrix σ ξ))
  dsimp only [Pi.add_apply] at h
  erw [integral_div, integral_add (integrable_slopeFourthTrace ρ hρ)
    (integrable_slopeFourthTrace σ hσ)] at h
  exact h

/-- The analytic estimate for the logarithmic gap. The actual
polygon-to-matrix area identities remain separate geometric theorems. -/
theorem slopeInteractionMoment_logarithmic_bound
    (ρ σ : Matrix (Fin 2) (Fin 2) (Measure ℝ))
    [∀ i j, IsFiniteMeasure (ρ i j)] [∀ i j, IsFiniteMeasure (σ i j)]
    (hρ : IsAdmissibleSlopeMatrix ρ) (hσ : IsAdmissibleSlopeMatrix σ)
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ min (1 / 64) (Real.exp (-1)))
    (hsecondρ : slopeSecondMoment ρ = 1 + ε)
    (hsecondσ : slopeSecondMoment σ = 1 + ε) :
    slopeInteractionMoment ρ σ ≤ 1 + 2176 * ε ^ 2 * Real.log (1 / ε) := by
  have hρ4 := slope_fourth_moment_bound ρ hρ hε hsmall hsecondρ
  have hσ4 := slope_fourth_moment_bound σ hσ hε hsmall hsecondσ
  have h := slopeInteractionMoment_le_mean ρ σ hρ hσ
  linarith

end VolumePolynomials

end InteractionSpectralBound

@[expose] public section InteractionFourier

/-! # Exact Fourier matrix of the product-edge body -/

noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators ComplexConjugate

namespace VolumePolynomials.PlanarEdges

open PlanarExtrusion PlanarMixedForm PlanarCorner OAI.Paper092

/-- Exchange the two sign indices. -/
def flipCorner (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

@[simp] theorem flipCorner_flip (i : Fin 2) : flipCorner (flipCorner i) = i := by
  fin_cases i <;> norm_num [flipCorner]

theorem flipCorner_eq_iff (i j : Fin 2) : flipCorner i = j ↔ i = flipCorner j := by
  constructor
  · intro h
    simpa using congrArg flipCorner h
  · intro h
    simpa using congrArg flipCorner h

theorem signIndex_neg {x : ℝ} (hx : x ≠ 0) : signIndex (-x) = flipCorner (signIndex x) := by
  rcases lt_or_gt_of_ne hx with hx | hx
  · simp [signIndex, flipCorner, not_le_of_gt hx, (neg_pos.mpr hx).le]
  · simp [signIndex, flipCorner, hx.le, not_le_of_gt (neg_neg_of_pos hx)]

theorem signIndex_pos_mul {a x : ℝ} (ha : 0 < a) : signIndex (a * x) = signIndex x := by
  unfold signIndex
  simp only [mul_nonneg_iff_of_pos_left ha]

theorem slopeAtom_axis {e : Plane} (he : e.1 = 0 ∨ e.2 = 0) : slopeAtom e = 0 := by
  have hw : atomWeight e = 0 := by
    ext
    change Real.sqrt (|e.1| * |e.2|) = 0
    rcases he with he | he <;> simp [he]
  rw [slopeAtom, hw, zero_smul]

theorem cornerAtom_axis {e : Plane} (he : e.1 = 0 ∨ e.2 = 0) (i j : Fin 2) :
    cornerAtom e i j = 0 := by
  simp only [cornerAtom, slopeAtom_axis he]
  split_ifs <;> rfl

theorem cornerMatrix_completed {ι : Type*} [Fintype ι] (e : ι → Plane) :
    cornerMatrix (completedEdges e) = cornerMatrix e := by
  ext i j : 2
  simp only [cornerMatrix, completedEdges, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have haxis (k : Fin 4) : cornerAtom (axisCompletion e k) i j = 0 := by
    apply cornerAtom_axis
    fin_cases k <;> simp [axisCompletion]
  simp only [haxis, Finset.sum_const_zero, add_zero]

theorem charFun_slopeAtom (e : Plane) (ξ : ℝ) :
    charFun (slopeAtom e) ξ = (atomWeight e : ℂ) *
      Complex.exp (((ξ * atomSlope e : ℝ) : ℂ) * Complex.I) := by
  simp only [charFun_apply_real, slopeAtom, integral_smul_nnreal_measure,
    integral_dirac, NNReal.smul_def, Complex.real_smul, Complex.ofReal_mul]

theorem charFun_cornerAtom (e : Plane) (i j : Fin 2) (ξ : ℝ) :
    charFun (cornerAtom e i j) ξ =
      if signIndex e.1 = i ∧ signIndex e.2 = j then charFun (slopeAtom e) ξ else 0 := by
  unfold cornerAtom
  split_ifs <;> simp

theorem charFun_cornerMatrix {ι : Type*} [Fintype ι] (e : ι → Plane)
    (i j : Fin 2) (ξ : ℝ) :
    charFun (cornerMatrix e i j) ξ = ∑ k, charFun (cornerAtom (e k) i j) ξ := by
  simp only [charFun_eq_integral_innerProbChar, cornerMatrix]
  exact integral_finsetSum_measure (fun k _ =>
    (BoundedContinuousFunction.innerProbChar ξ).integrable (cornerAtom (e k) i j))

theorem interactionEdge_axis_left {b c : Plane} (hb : b.1 = 0 ∨ b.2 = 0) :
    (interactionEdge b c).1 = 0 ∨ (interactionEdge b c).2 = 0 := by
  rcases hb with hb | hb
  · left
    simp [interactionEdge, hb]
  · left
    unfold interactionEdge
    split_ifs <;> simp [hb]

theorem interactionEdge_axis_right {b c : Plane} (hc : c.1 = 0 ∨ c.2 = 0) :
    (interactionEdge b c).1 = 0 ∨ (interactionEdge b c).2 = 0 := by
  rcases hc with hc | hc
  · left
    simp [interactionEdge, hc]
  · right
    unfold interactionEdge
    split_ifs <;> simp [hc]

theorem interactionEdge_weight {b c : Plane} (h : 0 < b.1 * c.1) :
    (atomWeight (interactionEdge b c) : ℝ) =
      (atomWeight b : ℝ) * (atomWeight c : ℝ) := by
  change Real.sqrt (|(interactionEdge b c).1| * |(interactionEdge b c).2|) =
    Real.sqrt (|b.1| * |b.2|) * Real.sqrt (|c.1| * |c.2|)
  rw [show interactionEdge b c = (-|c.1| * b.2, |b.1| * c.2) from
    by simp only [interactionEdge, ite_eq_left h]]
  simp only [abs_mul, abs_neg, abs_abs]
  rw [← Real.sqrt_mul (mul_nonneg (abs_nonneg b.1) (abs_nonneg b.2))]
  congr 1
  ring

theorem interactionEdge_slope {b c : Plane} (h : 0 < b.1 * c.1)
    (hb : b.2 ≠ 0) (hc : c.2 ≠ 0) :
    atomSlope (interactionEdge b c) = atomSlope c - atomSlope b := by
  have hb1 : b.1 ≠ 0 := fun hb1 => by simp [hb1] at h
  have hc1 : c.1 ≠ 0 := fun hc1 => by simp [hc1] at h
  simp only [atomSlope, interactionEdge, ite_eq_left h, abs_mul, abs_neg, abs_abs]
  rw [Real.log_div (mul_ne_zero (abs_ne_zero.mpr hb1) (abs_ne_zero.mpr hc))
      (mul_ne_zero (abs_ne_zero.mpr hc1) (abs_ne_zero.mpr hb)),
    Real.log_mul (abs_ne_zero.mpr hb1) (abs_ne_zero.mpr hc),
    Real.log_mul (abs_ne_zero.mpr hc1) (abs_ne_zero.mpr hb),
    Real.log_div (abs_ne_zero.mpr hc) (abs_ne_zero.mpr hc1),
    Real.log_div (abs_ne_zero.mpr hb) (abs_ne_zero.mpr hb1)]
  ring

theorem charFun_interactionAtom {b c : Plane} (h : 0 < b.1 * c.1) (ξ : ℝ) :
    charFun (slopeAtom (interactionEdge b c)) ξ =
      conj (charFun (slopeAtom b) ξ) * charFun (slopeAtom c) ξ := by
  by_cases hb : b.2 = 0
  · rw [slopeAtom_axis (interactionEdge_axis_left (Or.inr hb)),
      slopeAtom_axis (Or.inr hb)]
    simp
  by_cases hc : c.2 = 0
  · rw [slopeAtom_axis (interactionEdge_axis_right (Or.inr hc)),
      slopeAtom_axis (Or.inr hc)]
    simp
  rw [← charFun_neg, charFun_slopeAtom, charFun_slopeAtom, charFun_slopeAtom]
  have hw := interactionEdge_weight h
  have hwc : (atomWeight (interactionEdge b c) : ℂ) =
      (atomWeight b : ℂ) * (atomWeight c : ℂ) := by exact_mod_cast hw
  rw [hwc, interactionEdge_slope h hb hc]
  have he : (((ξ * (atomSlope c - atomSlope b) : ℝ) : ℂ) * Complex.I) =
      (((-ξ * atomSlope b : ℝ) : ℂ) * Complex.I) +
      (((ξ * atomSlope c : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_add]
  ring

theorem cornerAtom_fourier_product_sum (b c : Plane) (j k : Fin 2) (ξ : ℝ) :
    (∑ i, conj (charFun (cornerAtom b i j) ξ) * charFun (cornerAtom c i k) ξ) =
      if signIndex b.1 = signIndex c.1 ∧ signIndex b.2 = j ∧ signIndex c.2 = k
        then conj (charFun (slopeAtom b) ξ) * charFun (slopeAtom c) ξ else 0 := by
  have hterm (i : Fin 2) :
      conj (charFun (cornerAtom b i j) ξ) * charFun (cornerAtom c i k) ξ =
        if signIndex b.1 = i then
          (if signIndex b.1 = signIndex c.1 ∧ signIndex b.2 = j ∧ signIndex c.2 = k
            then conj (charFun (slopeAtom b) ξ) * charFun (slopeAtom c) ξ else 0) else 0 := by
    rw [charFun_cornerAtom, charFun_cornerAtom]
    by_cases hi : signIndex b.1 = i
    · subst i
      by_cases hc : signIndex b.1 = signIndex c.1 <;>
        by_cases hj : signIndex b.2 = j <;> by_cases hk : signIndex c.2 = k <;>
        simp [hc, hj, hk, eq_comm]
    · simp [hi]
  simp_rw [hterm]
  simp

theorem charFun_interactionCornerAtom (b c : Plane) (i j : Fin 2) (ξ : ℝ) :
    charFun (cornerAtom (interactionEdge b c) i j) ξ =
      ∑ k, conj (charFun (cornerAtom b k (flipCorner i)) ξ) *
        charFun (cornerAtom c k j) ξ := by
  by_cases hb : b.1 = 0 ∨ b.2 = 0
  · rw [cornerAtom_axis (interactionEdge_axis_left hb)]
    simp only [cornerAtom_axis hb, charFun_zero_measure, map_zero, zero_mul,
      Finset.sum_const_zero]
  by_cases hc : c.1 = 0 ∨ c.2 = 0
  · rw [cornerAtom_axis (interactionEdge_axis_right hc)]
    simp only [cornerAtom_axis hc, charFun_zero_measure, mul_zero, Finset.sum_const_zero]
  have hb1 : b.1 ≠ 0 := fun h => hb (Or.inl h)
  have hb2 : b.2 ≠ 0 := fun h => hb (Or.inr h)
  have hc1 : c.1 ≠ 0 := fun h => hc (Or.inl h)
  have hc2 : c.2 ≠ 0 := fun h => hc (Or.inr h)
  rw [cornerAtom_fourier_product_sum]
  simp only [signIndex_eq_iff hb1 hc1]
  by_cases h : 0 < b.1 * c.1
  · have hs1 : signIndex (interactionEdge b c).1 = flipCorner (signIndex b.2) := by
      rw [interactionEdge, ite_eq_left h]
      change signIndex (-|c.1| * b.2) = _
      rw [show -|c.1| * b.2 = |c.1| * (-b.2) by ring,
        signIndex_pos_mul (abs_pos.mpr hc1), signIndex_neg hb2]
    have hs2 : signIndex (interactionEdge b c).2 = signIndex c.2 := by
      rw [interactionEdge, ite_eq_left h]
      exact signIndex_pos_mul (abs_pos.mpr hb1)
    rw [charFun_cornerAtom, hs1, hs2, charFun_interactionAtom h]
    simp only [flipCorner_eq_iff, h, true_and]
  · simp only [h, false_and, ite_false]
    simp [interactionEdge, h, cornerAtom_axis (e := (0 : Plane)) (Or.inl rfl)]

/-- Permutation matrix interchanging the two sign sectors. -/
def cornerSwapMatrix : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if j = flipCorner i then 1 else 0

theorem cornerSwapMatrix_mul (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (cornerSwapMatrix * M) i j = M (flipCorner i) j := by
  simp [cornerSwapMatrix, Matrix.mul_apply]

theorem productEdges_fourier {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : ι → Plane) (c : κ → Plane) (ξ : ℝ) :
    slopeFourierMatrix (cornerMatrix (productEdges b c)) ξ =
      cornerSwapMatrix * (slopeFourierMatrix (cornerMatrix b) ξ)ᴴ *
        slopeFourierMatrix (cornerMatrix c) ξ := by
  ext i j
  rw [Matrix.mul_assoc, cornerSwapMatrix_mul]
  simp only [slopeFourierMatrix, charFun_cornerMatrix, productEdges,
    Fintype.sum_prod_type, charFun_interactionCornerAtom,
    Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum]
  calc
    _ = ∑ a, ∑ k, ∑ d,
        conj (charFun (cornerAtom (b a) k (flipCorner i)) ξ) *
          charFun (cornerAtom (c d) k j) ξ :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ k, ∑ a, ∑ d,
        conj (charFun (cornerAtom (b a) k (flipCorner i)) ξ) *
          charFun (cornerAtom (c d) k j) ξ := Finset.sum_comm
    _ = _ := by
      symm
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      simp only [starRingEnd_apply]

/-- Exact product formula including the four added axis edges. -/
theorem completed_productEdges_fourier {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : ι → Plane) (c : κ → Plane) (ξ : ℝ) :
    slopeFourierMatrix (cornerMatrix (completedEdges (productEdges b c))) ξ =
      cornerSwapMatrix * (slopeFourierMatrix (cornerMatrix b) ξ)ᴴ *
        slopeFourierMatrix (cornerMatrix c) ξ := by
  rw [cornerMatrix_completed, productEdges_fourier]

theorem matrixSecondTrace_cornerSwap (M : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixSecondTrace (cornerSwapMatrix * M) = matrixSecondTrace M := by
  simp only [matrixSecondTrace_eq_sum, cornerSwapMatrix_mul, Fin.sum_univ_two]
  norm_num [flipCorner]
  ring

theorem productEdge_secondMoment {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : ι → Plane) (c : κ → Plane) :
    slopeSecondMoment (cornerMatrix (completedEdges (productEdges b c))) =
      slopeInteractionMoment (cornerMatrix b) (cornerMatrix c) := by
  unfold slopeSecondMoment slopeInteractionMoment
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro ξ
  change matrixSecondTrace (slopeFourierMatrix (cornerMatrix (completedEdges
    (productEdges b c))) ξ) =
    matrixSecondTrace ((slopeFourierMatrix (cornerMatrix b) ξ)ᴴ *
      slopeFourierMatrix (cornerMatrix c) ξ)
  rw [completed_productEdges_fourier, Matrix.mul_assoc, matrixSecondTrace_cornerSwap]

end VolumePolynomials.PlanarEdges

end
end InteractionFourier

@[expose] public section InteractionGeometryBounds

/-! # The area bounds for the actual product-edge body

These estimates use its proved finite edge representation and exact Fourier
matrix, followed by the arbitrary-measure contraction and fourth-moment lemmas.
The three-dimensional mixed-volume identification is a separate geometric step.
-/

noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators ComplexConjugate

namespace VolumePolynomials

theorem IsEuclideanContraction.conjTranspose {F : Matrix (Fin 2) (Fin 2) ℂ}
    (hF : IsEuclideanContraction F) : IsEuclideanContraction Fᴴ := by
  rw [isEuclideanContraction_iff_operatorNorm_le_one,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_toContinuousLinearMap,
    LinearIsometryEquiv.norm_map]
  exact (isEuclideanContraction_iff_operatorNorm_le_one F).mp hF

theorem matrixSecondTrace_conjTranspose (F : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixSecondTrace Fᴴ = matrixSecondTrace F := by
  simp only [matrixSecondTrace_eq_sum, Matrix.conjTranspose_apply,
    ← starRingEnd_apply, Complex.normSq_conj]
  exact Finset.sum_comm (f := fun i j : Fin 2 => Complex.normSq (F j i))

theorem matrixSecondTrace_mul_le_right (F G : Matrix (Fin 2) (Fin 2) ℂ)
    (hF : IsEuclideanContraction F) : matrixSecondTrace (F * G) ≤ matrixSecondTrace G := by
  rw [matrixSecondTrace_eq_sum, Finset.sum_comm, matrixSecondTrace_eq_sum]
  calc
    (∑ j, ∑ i, Complex.normSq ((F * G) i j)) ≤ ∑ j, ∑ k, Complex.normSq (G k j) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hF (fun k => G k j)
    _ = ∑ k, ∑ j, Complex.normSq (G k j) := Finset.sum_comm

theorem mixed_matrix_trace_le_second (F G : Matrix (Fin 2) (Fin 2) ℂ)
    (hF : IsEuclideanContraction F) (hG : IsEuclideanContraction G) :
    matrixSecondTrace (Fᴴ * G) ≤ matrixSecondTrace F ∧
      matrixSecondTrace (Fᴴ * G) ≤ matrixSecondTrace G := by
  constructor
  · have he : matrixSecondTrace (Fᴴ * G) = matrixSecondTrace (Gᴴ * F) := by
      rw [← matrixSecondTrace_conjTranspose (Fᴴ * G), Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    rw [he]
    exact matrixSecondTrace_mul_le_right _ _ hG.conjTranspose
  · exact matrixSecondTrace_mul_le_right _ _ hF.conjTranspose

theorem slopeInteractionMoment_le_second
    (ρ σ : Matrix (Fin 2) (Fin 2) (Measure ℝ))
    [∀ i j, IsFiniteMeasure (ρ i j)] [∀ i j, IsFiniteMeasure (σ i j)]
    (hρ : IsAdmissibleSlopeMatrix ρ) (hσ : IsAdmissibleSlopeMatrix σ) :
    slopeInteractionMoment ρ σ ≤ slopeSecondMoment ρ ∧
      slopeInteractionMoment ρ σ ≤ slopeSecondMoment σ := by
  have hp (ξ : ℝ) := mixed_matrix_trace_le_second (slopeFourierMatrix ρ ξ)
    (slopeFourierMatrix σ ξ) (admissible_fourier_contraction ρ hρ ξ)
    (admissible_fourier_contraction σ hσ ξ)
  exact ⟨integral_mono (integrable_slopeInteractionTrace ρ σ hρ hσ)
      (integrable_slopeSecondTrace ρ) (fun ξ => (hp ξ).1),
    integral_mono (integrable_slopeInteractionTrace ρ σ hρ hσ)
      (integrable_slopeSecondTrace σ) (fun ξ => (hp ξ).2)⟩

namespace PlanarEdges

open PlanarExtrusion PlanarMixedForm PlanarCorner OAI.Paper092

theorem productEdge_body_area_ge_inputs {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B C Q : ConvexBody Plane} {b : ι → Plane} {c : κ → Plane}
    (hB : Represents B b) (hC : Represents C c)
    (hBw : width B = 1) (hBh : height B = 1)
    (hCw : width C = 1) (hCh : height C = 1)
    (hQ : Represents Q (completedEdges (productEdges b c)))
    (hQw : width Q = 1) (hQh : height Q = 1) :
    max (volume.real (B : Set Plane)) (volume.real (C : Set Plane)) ≤
      volume.real (Q : Set Plane) := by
  have h := slopeInteractionMoment_le_second (cornerMatrix b) (cornerMatrix c)
    (hB.admissible hBw hBh) (hC.admissible hCw hCh)
  have hQmoment := hQ.unit_second_moment hQw hQh
  rw [productEdge_secondMoment] at hQmoment
  rw [hB.unit_second_moment hBw hBh, hC.unit_second_moment hCw hCh] at h
  exact max_le (by linarith [h.1]) (by linarith [h.2])

/-- The upper logarithmic deficit for the constructed
body, with explicit absolute constants and a full real parameter interval. -/
theorem productEdge_body_logarithmic_deficit {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B C Q : ConvexBody Plane} {b : ι → Plane} {c : κ → Plane}
    (hB : Represents B b) (hC : Represents C c)
    (hBw : width B = 1) (hBh : height B = 1)
    (hCw : width C = 1) (hCh : height C = 1)
    (hQ : Represents Q (completedEdges (productEdges b c)))
    (hQw : width Q = 1) (hQh : height Q = 1)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : 2 * δ ≤ min (1 / 64) (Real.exp (-1)))
    (hBa : volume.real (B : Set Plane) = 1 / 2 - δ)
    (hCa : volume.real (C : Set Plane) = 1 / 2 - δ) :
    1 / 2 - volume.real (Q : Set Plane) ≤ 4352 * δ ^ 2 * Real.log (1 / δ) := by
  have hb2 : slopeSecondMoment (cornerMatrix b) = 1 + 2 * δ := by
    rw [hB.unit_second_moment hBw hBh, hBa]
    ring
  have hc2 : slopeSecondMoment (cornerMatrix c) = 1 + 2 * δ := by
    rw [hC.unit_second_moment hCw hCh, hCa]
    ring
  have h := slopeInteractionMoment_logarithmic_bound (cornerMatrix b) (cornerMatrix c)
    (hB.admissible hBw hBh) (hC.admissible hCw hCh)
    (mul_pos (by norm_num) hδ) hsmall hb2 hc2
  have hQmoment := hQ.unit_second_moment hQw hQh
  rw [productEdge_secondMoment] at hQmoment
  have hlog : Real.log (1 / (2 * δ)) ≤ Real.log (1 / δ) := by
    apply Real.log_le_log (by positivity)
    exact one_div_le_one_div_of_le hδ (by linarith)
  have hlogmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4352 * δ ^ 2 by positivity)
  nlinarith

/-- The version with separate deficits is used before taking a Hausdorff
limit; inscribed approximation need not preserve the two areas exactly. -/
theorem productEdge_body_logarithmic_deficits {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B C Q : ConvexBody Plane} {b : ι → Plane} {c : κ → Plane}
    (hB : Represents B b) (hC : Represents C c)
    (hBw : width B = 1) (hBh : height B = 1)
    (hCw : width C = 1) (hCh : height C = 1)
    (hQ : Represents Q (completedEdges (productEdges b c)))
    (hQw : width Q = 1) (hQh : height Q = 1)
    {δB δC : ℝ} (hδB : 0 < δB) (hδC : 0 < δC)
    (hsmallB : 2 * δB ≤ min (1 / 64) (Real.exp (-1)))
    (hsmallC : 2 * δC ≤ min (1 / 64) (Real.exp (-1)))
    (hBa : volume.real (B : Set Plane) = 1 / 2 - δB)
    (hCa : volume.real (C : Set Plane) = 1 / 2 - δC) :
    1 / 2 - volume.real (Q : Set Plane) ≤
      2176 * (δB ^ 2 * Real.log (1 / δB) + δC ^ 2 * Real.log (1 / δC)) := by
  have hb2 : slopeSecondMoment (cornerMatrix b) = 1 + 2 * δB := by
    rw [hB.unit_second_moment hBw hBh, hBa]
    ring
  have hc2 : slopeSecondMoment (cornerMatrix c) = 1 + 2 * δC := by
    rw [hC.unit_second_moment hCw hCh, hCa]
    ring
  have hb := slope_fourth_moment_bound (cornerMatrix b) (hB.admissible hBw hBh)
    (mul_pos (by norm_num) hδB) hsmallB hb2
  have hc := slope_fourth_moment_bound (cornerMatrix c) (hC.admissible hCw hCh)
    (mul_pos (by norm_num) hδC) hsmallC hc2
  have hi := slopeInteractionMoment_le_mean (cornerMatrix b) (cornerMatrix c)
    (hB.admissible hBw hBh) (hC.admissible hCw hCh)
  have hQmoment := hQ.unit_second_moment hQw hQh
  rw [productEdge_secondMoment] at hQmoment
  have hlog (δ : ℝ) (hδ : 0 < δ) :
      δ ^ 2 * Real.log (1 / (2 * δ)) ≤ δ ^ 2 * Real.log (1 / δ) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg δ)
    apply Real.log_le_log (by positivity)
    exact one_div_le_one_div_of_le hδ (by linarith)
  nlinarith [hlog δB hδB, hlog δC hδC]

end PlanarEdges
end VolumePolynomials

end
end InteractionGeometryBounds

end Papers.HeineShephard
