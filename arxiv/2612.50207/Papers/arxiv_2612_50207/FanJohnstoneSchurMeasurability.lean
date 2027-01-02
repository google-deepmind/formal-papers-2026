/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteEdgeSpectralContinuity
public import Papers.arxiv_2612_50207.SmallestSchurSign
public import Papers.arxiv_2612_50207.RidgeHatSpectrumContinuity
public import Papers.arxiv_2612_50207.SignedSchurEigenvalue
import Mathlib.Tactic

/-! # Measurability of the finite conditional edge and the Schur residual -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Set Matrix
open scoped MatrixOrder

/-- A positive endpoint in the defining infimum contains the first critical point.
Representing the same weights at level one identifies this point even when the
original level is negative. -/
private theorem criticalPoint_at_one {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (h : Fin n → ℝ) (t : ℝ) (hP : 0 < t / ((⨆ j, h j) - t^2)) :
    let k := fun j ↦ 1 - finiteSchurWeights h t j
    1 < Real.sqrt (⨆ j, k j) ∧
      finiteSchurCriticalPoint p h t = finiteSchurCriticalPoint p k 1 := by
  intro k
  let H := ⨆ j, h j
  let K := ⨆ j, k j
  let P := t / (H-t^2)
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨j,hj⟩ : ∃ j, h j = H := exists_eq_ciSup_of_finite
  have ht : t ≠ 0 := by intro h0; simp [h0] at hP
  have hd : H-t^2 ≠ 0 := by
    intro h0
    change 0 < t / (H-t^2) at hP
    simp [h0] at hP
  have hid : P*(k j-1) = 1 := by
    change t / (H-t^2) * ((1-(t-h j/t))-1) = 1
    rw [hj]
    field_simp [ht,hd]
    ring
  have hle : 1 ≤ P*(K-1) := hid.ge.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (le_ciSup (finite_range k).bddAbove j) 1) hP.le)
  have hk : 0 < K-1 := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hle) hP.le
  have htop : 1 < Real.sqrt K := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr (by linarith)
  have hbound : 1/(K-1) ≤ P := (div_le_iff₀ hk).mpr hle
  have hw : finiteSchurWeights k 1 = finiteSchurWeights h t := by
    funext i
    simp [finiteSchurWeights,k]
  obtain ⟨hv,heq⟩ := finiteSchurCriticalPoint_spec hn hp k zero_lt_one htop
  rw [hw] at heq
  let v := finiteSchurCriticalPoint p k 1
  change v ∈ Ioo 0 (1/(K-1^2)) at hv
  rw [one_pow] at hv
  refine ⟨htop,?_⟩
  apply IsLeast.csInf_eq
  refine ⟨⟨⟨hv.1,hv.2.trans_le hbound⟩,heq⟩,?_⟩
  intro z hz
  by_contra! hzlt
  have heq' := (finiteSchurEdge_unique_before_pole hn hp k zero_lt_one htop).1
  have hz' : z ∈ Ioo 0 (1/(K-1^2)) := by
    rw [one_pow]
    exact ⟨hz.1.1,hzlt.trans hv.2⟩
  have hun : z=v := heq'.unique ⟨hz',by
      change finiteEdgeEquation (finiteSchurWeights k 1) z = _
      rw [hw]
      exact hz.2⟩ ⟨by simpa only [one_pow] using hv,by
        change finiteEdgeEquation (finiteSchurWeights k 1) v = _
        rw [hw]
        exact heq⟩
  exact hzlt.ne hun

/-- The infimum defining the finite critical point is measurable in both the
spectrum and the evaluation level, with the manuscript's total definition. -/
theorem finiteSchurCriticalPoint_measurable_levels {Ω : Type*} [MeasurableSpace Ω]
    {n p : ℕ} (hn : 0<n) (hp : 0<p) (h : Ω → Fin n → ℝ) (T : Ω → ℝ)
    (hh : Measurable h) (hT : Measurable T) :
    Measurable (fun ω ↦ finiteSchurCriticalPoint p (h ω) (T ω)) := by
  classical
  let D := {k : Fin n → ℝ | 1 < Real.sqrt (⨆ j, k j)}
  have hD : IsOpen D := isOpen_lt continuous_const
    (Real.continuous_sqrt.comp (finiteSpectrumMax_continuous hn))
  let f := fun k : Fin n → ℝ ↦ finiteSchurCriticalPoint p k 1
  have hc : ContinuousOn f D := fun k hk ↦
    (finiteSchurCriticalPoint_analyticAt_spectrum hn hp k zero_lt_one hk).continuousAt.continuousWithinAt
  let g := D.piecewise f (fun _ ↦ 0)
  have hg : Measurable g := hc.measurable_piecewise continuous_const.continuousOn hD.measurableSet
  let k := fun ω j ↦ 1 - finiteSchurWeights (h ω) (T ω) j
  have hk : Measurable k := by
    apply Measurable.of_eval
    intro i
    exact measurable_const.sub (hT.sub (((measurable_pi_apply i).comp hh).div hT))
  let P := fun ω ↦ T ω / ((⨆ j, h ω j) - (T ω)^2)
  have hP : Measurable P := hT.div (((finiteSpectrumMax_continuous hn).measurable.comp hh).sub (hT.pow_const 2))
  let A := {ω | 0 < P ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hP
  have hpiece : Measurable (A.piecewise (g ∘ k) (fun _ ↦ (0:ℝ))) :=
    (hg.comp hk).piecewise hA measurable_const
  convert hpiece using 1
  funext ω
  by_cases hω : ω ∈ A
  · have hw := criticalPoint_at_one hn hp (h ω) (T ω) hω
    simpa only [Set.piecewise,ite_eq_left hω,Function.comp_apply,g,
      ite_eq_left (show k ω ∈ D from hw.1),f] using hw.2
  · have hle : P ω ≤ 0 := le_of_not_gt hω
    have hemp : {u : ℝ | u ∈ Ioo 0 (P ω) ∧
        finiteEdgeEquation (finiteSchurWeights (h ω) (T ω)) u = (p:ℝ)/n} = ∅ := by
      ext u
      simp [Ioo_eq_empty_of_le hle]
    simp only [Set.piecewise,ite_eq_right hω]
    change sInf _ = 0
    rw [hemp,Real.sInf_empty]

/-- The finite shifted edge is measurable at an arbitrary measurable level. -/
theorem finiteShiftedEdge_measurable_levels {Ω : Type*} [MeasurableSpace Ω]
    {n p : ℕ} (hn : 0<n) (hp : 0<p) (x : ℝ) (h : Ω → Fin n → ℝ) (T : Ω → ℝ)
    (hh : Measurable h) (hT : Measurable T) :
    Measurable (fun ω ↦ finiteShiftedEdge p x (h ω) (T ω)) := by
  have hu := finiteSchurCriticalPoint_measurable_levels hn hp h T hh hT
  have hw (i : Fin n) : Measurable (fun ω ↦ finiteSchurWeights (h ω) (T ω) i) :=
    hT.sub (((measurable_pi_apply i).comp hh).div hT)
  unfold finiteShiftedEdge finiteEdgeMap
  fun_prop

private theorem measurable_matrix_entry {Ω : Type*} [MeasurableSpace Ω] {i j : ℕ}
    {A : Ω → Matrix (Fin i) (Fin j) ℝ} (hA : Measurable A) (a : Fin i) (b : Fin j) :
    Measurable (fun ω ↦ A ω a b) :=
  (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hA)

private theorem measurable_matrix_product {Ω : Type*} [MeasurableSpace Ω] {i j k : ℕ}
    (A : Ω → Matrix (Fin i) (Fin j) ℝ) (B : Ω → Matrix (Fin j) (Fin k) ℝ)
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun ω ↦ A ω * B ω) := by
  apply Measurable.of_eval; intro a; apply Measurable.of_eval; intro b
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum Finset.univ
    fun j _ ↦ (measurable_matrix_entry hA a j).mul (measurable_matrix_entry hB j b)

private theorem measurable_signed_weight {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (H : Ω → Matrix (Fin r) (Fin r) ℝ) (T : Ω → ℝ) (hH : Measurable H) (hT : Measurable T) :
    Measurable (fun ω ↦ T ω • (1 : Matrix (Fin r) (Fin r) ℝ) - (T ω)⁻¹ • H ω) := by
  apply Measurable.of_eval; intro a; apply Measurable.of_eval; intro b
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  exact (hT.mul_const ((1 : Matrix (Fin r) (Fin r) ℝ) a b)).sub
    (hT.inv.mul (measurable_matrix_entry hH a b))

private theorem measurable_shifted_schur {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (A : Ω → Matrix (Fin p) (Fin p) ℝ) (T : Ω → ℝ) (k x : ℝ)
    (hA : Measurable A) (hT : Measurable T) :
    Measurable (fun ω ↦ (T ω*x) • (1 : Matrix (Fin p) (Fin p) ℝ) + k • A ω) := by
  apply Measurable.of_eval; intro a; apply Measurable.of_eval; intro b
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact ((hT.mul_const x).mul_const ((1 : Matrix (Fin p) (Fin p) ℝ) a b)).add
    ((measurable_matrix_entry hA a b).const_mul k)

private theorem measurable_signed_schur {Ω : Type*} [MeasurableSpace Ω]
    {n r p q : ℕ} (hn : 0<n) (x y : ℝ) (hy : 0<y)
    (X : Ω → Matrix (Fin r) (Fin p) ℝ) (Y : Ω → Matrix (Fin r) (Fin q) ℝ)
    (T : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y) (hT : Measurable T) :
    Measurable (fun ω ↦ signedSampleSchur n (X ω) (Y ω) x y (T ω)) := by
  let H := fun ω ↦ ridgeHatMatrix n (Y ω) y
  have hH : Measurable H := (ridgeHatMatrix_continuous_data hn y hy).measurable.comp hY
  let W := fun ω ↦ T ω • (1 : Matrix (Fin r) (Fin r) ℝ) - (T ω)⁻¹ • H ω
  have hW : Measurable W := measurable_signed_weight H T hH hT
  let Xtr := fun ω ↦ (X ω)ᵀ
  have hXtr : Measurable Xtr := continuous_id.matrix_transpose.measurable.comp hX
  have h1 := measurable_matrix_product Xtr W hXtr hW
  have h2 := measurable_matrix_product (fun ω ↦ Xtr ω * W ω) X h1 hX
  exact measurable_shifted_schur (fun ω ↦ Xtr ω * W ω * X ω) T ((n:ℝ)⁻¹) x h2 hT

private theorem measurable_eigen_on_hermitian {p : ℕ} (j : Fin (Fintype.card (Fin p))) :
    Measurable (fun a : {a : Matrix (Fin p) (Fin p) ℝ // a.IsHermitian} ↦
      a.property.eigenvalues₀ j) :=
  (continuous_orderedHermitianEigenvalue (ι := Fin p) j).measurable

private theorem measurable_ordered_eigen {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (A : Ω → Matrix (Fin p) (Fin p) ℝ) (hA : Measurable A)
    (hH : ∀ ω, (A ω).IsHermitian) (j : Fin (Fintype.card (Fin p))) :
    Measurable (fun ω ↦ (hH ω).eigenvalues₀ j) := by
  let g (ω : Ω) : {a : Matrix (Fin p) (Fin p) ℝ // a.IsHermitian} := ⟨A ω,hH ω⟩
  have hg : Measurable g := Measurable.subtype_mk hA
  let f (a : {a : Matrix (Fin p) (Fin p) ℝ // a.IsHermitian}) := a.property.eigenvalues₀ j
  change Measurable (f ∘ g)
  exact (measurable_eigen_on_hermitian (p := p) j).comp hg

private theorem signed_sample_min_eq {n r p q : ℕ} (X : Matrix (Fin r) (Fin p) ℝ)
    (Y : Matrix (Fin r) (Fin q) ℝ) (x y t : ℝ) (hp : 0<p) :
    signedSampleSchurMinEigenvalue n X Y x y hp t =
      (signedSampleSchur_isHermitian n X Y x y t).eigenvalues₀
        ((⟨p-1,by omega⟩ : Fin p).cast (Fintype.card_fin p).symm) := rfl

/-- The smallest eigenvalue of the signed sample Schur matrix is measurable in
the two designs and in the evaluation level. -/
theorem signedSampleSchurMinEigenvalue_measurable {Ω : Type*} [MeasurableSpace Ω]
    {n r p q : ℕ} (hn : 0<n) (hp : 0<p) (x y : ℝ) (hy : 0<y)
    (X : Ω → Matrix (Fin r) (Fin p) ℝ) (Y : Ω → Matrix (Fin r) (Fin q) ℝ)
    (T : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y) (hT : Measurable T) :
    Measurable (fun ω ↦ signedSampleSchurMinEigenvalue n (X ω) (Y ω) x y hp (T ω)) := by
  simp only [signed_sample_min_eq]
  exact measurable_ordered_eigen (fun ω ↦ signedSampleSchur n (X ω) (Y ω) x y (T ω))
    (measurable_signed_schur hn x y hy X Y T hX hY hT)
    (fun ω ↦ signedSampleSchur_isHermitian n (X ω) (Y ω) x y (T ω)) _

/-- Measurability of the raw residual used in the product-law tail bound,
including realizations outside the regularity event. -/
theorem ridgeHatSchurResidual_measurable {Ω : Type*} [MeasurableSpace Ω]
    {n p q : ℕ} (hn : 0<n) (hp : 0<p) (x y : ℝ) (hy : 0<y)
    (X : Ω → Matrix (Fin n) (Fin p) ℝ) (Y : Ω → Matrix (Fin n) (Fin q) ℝ)
    (T : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y) (hT : Measurable T) :
    Measurable (fun ω ↦ signedSampleSchurMinEigenvalue n (X ω) (Y ω) x y hp (T ω) -
      finiteShiftedEdge p x (ridgeHatSpectrum hn y hy (Y ω)) (T ω)) :=
  (signedSampleSchurMinEigenvalue_measurable hn hp x y hy X Y T hX hY hT).sub
    (finiteShiftedEdge_measurable_levels hn hp x (fun ω ↦ ridgeHatSpectrum hn y hy (Y ω)) T
      ((ridgeHatSpectrum_continuous hn y hy).measurable.comp hY) hT)

end Papers.arxiv_2612_50207
