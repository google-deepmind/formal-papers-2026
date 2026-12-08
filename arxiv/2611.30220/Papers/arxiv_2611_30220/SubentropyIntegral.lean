/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.DensityDeterminant
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# Subentropy and the reciprocal determinant integral

Adapted for arXiv:2611.30220v1 from the author's companion and the Apache-2.0 subentropy
proofs of the Omega Institute, revision `d3e1e931e66ad4a3f54c95ef96cf723edcd7e792`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Representations

open Matrix MeasureTheory Set Filter
open scoped BigOperators Topology ComplexOrder
open DeterminantComparison

/-- The determinant kernel on the positive real half-line. -/
@[expose] def subentropyKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  t / (1 + t) - ((Matrix.det (1 + (t⁻¹ : ℝ) • A)).re)⁻¹

/-- The determinant-integral representation of subentropy. -/
@[expose] def matrixSubentropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), subentropyKernel A t

/-- The kernel of a diagonal matrix is its classical product kernel. -/
theorem kernel_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (t : ℝ) (ht : t ≠ 0) :
    subentropyKernel (Matrix.diagonal (fun i ↦ (p i : ℂ))) t =
      t / (1 + t) - ∏ i, t / (t + p i) := by
  have hdiag : (1 : Matrix ι ι ℂ) + (t⁻¹ : ℝ) • diagonal (fun i ↦ (p i : ℂ)) =
      diagonal (fun i ↦ ((1 + t⁻¹ * p i : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
    · simp [hij]
  rw [subentropyKernel, hdiag, Matrix.det_diagonal]
  simp only [← Complex.ofReal_prod, Complex.ofReal_re]
  congr 1
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [show 1 + t⁻¹ * p i = (t + p i) / t by field_simp]
  simp [div_eq_mul_inv]

private theorem log_difference_limit (a b : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.log (t + a) - Real.log (t + b)) atTop (𝓝 0) := by
  convert (Real.tendsto_log_comp_add_sub_log a).sub
    (Real.tendsto_log_comp_add_sub_log b) using 1 <;> simp only [sub_sub_sub_cancel_right, sub_self]

/-- Integrability and evaluation of a convergent reciprocal difference. -/
theorem ordered_reciprocal_difference (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ ↦ 1 / (t + a) - 1 / (t + b)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), 1 / (t + a) - 1 / (t + b)) = Real.log b - Real.log a := by
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt
      (fun t : ℝ ↦ Real.log (t + a) - Real.log (t + b))
      (1 / (t + a) - 1 / (t + b)) t := by
    intro t ht
    have hta : 0 < t + a := by linarith [ht.out]
    have htb : 0 < t + b := by linarith
    convert (((hasDerivAt_id t).add_const a).log hta.ne').sub
      (((hasDerivAt_id t).add_const b).log htb.ne') using 1 <;> rfl
  have hp : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ 1 / (t + a) - 1 / (t + b) := by
    intro t ht
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by linarith [ht.out]) (by linarith)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp (log_difference_limit a b), ?_⟩
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hd hp (log_difference_limit a b)

/-- Integrability and evaluation of every shifted inverse power of order at least two. -/
theorem inverse_power (a : ℝ) (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ 1 / (t + a) ^ (n + 2)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), 1 / (t + a) ^ (n + 2)) =
        1 / (((n : ℝ) + 1) * a ^ (n + 1)) := by
  have hexp : -((n + 2 : ℕ) : ℝ) < -1 := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have heq : (fun t : ℝ ↦ (t + a) ^ (-((n + 2 : ℕ) : ℝ))) =
      (fun t : ℝ ↦ 1 / (t + a) ^ (n + 2)) := by
    funext t
    rw [Real.rpow_neg_natCast, _root_.zpow_neg, zpow_natCast, one_div]
  refine ⟨?_, ?_⟩
  · rw [← heq]
    exact integrableOn_add_rpow_Ioi_of_lt hexp (by linarith)
  · have hshift := (measurePreserving_add_right volume a).setIntegral_preimage_emb
      (MeasurableEquiv.addRight a).measurableEmbedding
      (fun t : ℝ ↦ t ^ (-((n + 2 : ℕ) : ℝ))) (Ioi a)
    have hpre : (fun t : ℝ ↦ t + a) ⁻¹' Ioi a = Ioi 0 := by
      ext t
      simp
    rw [hpre, heq, integral_Ioi_rpow_of_lt hexp ha] at hshift
    rw [hshift]
    have hpower : -((n + 2 : ℕ) : ℝ) + 1 = -((n + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hpower, Real.rpow_neg_natCast, _root_.zpow_neg, zpow_natCast]
    push_cast
    field_simp

private theorem reciprocal_product_tangent {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    1 - ∑ i, (b i - a i) / a i ≤ ∏ i, a i / b i := by
  have hlog : ∑ i, Real.log (b i / a i) ≤ ∑ i, (b i - a i) / a i := by
    apply Finset.sum_le_sum
    intro i _
    convert Real.log_le_sub_one_of_pos (div_pos (hb i) (ha i)) using 1
    field_simp [(ha i).ne']
  have hexp := Real.add_one_le_exp (-∑ i, Real.log (b i / a i))
  have heq : Real.exp (-∑ i, Real.log (b i / a i)) = ∏ i, a i / b i := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [Real.exp_neg, Real.exp_log (div_pos (hb i) (ha i)), inv_div]
  rw [heq] at hexp
  linarith

private theorem one_add_sum_le_product {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hai := ha i (Finset.mem_insert_self i s)
    have has : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hs := Finset.sum_nonneg has
    have h := mul_le_mul_of_nonneg_left (ih has) (by linarith : 0 ≤ 1 + a i)
    nlinarith

/-- Every classical probability vector has a nonnegative kernel with the sharp
vertex envelope, including vectors containing zero coordinates. -/
theorem classical_kernel_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (x : ι) (t : ℝ) (ht : 0 < t) :
    0 ≤ subentropyKernel (diagonal (fun i ↦ (p i : ℂ))) t ∧
      subentropyKernel (diagonal (fun i ↦ (p i : ℂ))) t ≤
        (1 - p x) / (1 + t)^2 := by
  rw [kernel_diagonal p t ht.ne']
  have ht1 : 0 < 1 + t := by linarith
  have hpi : ∀ i, 0 < t + p i := fun i ↦ add_pos_of_pos_of_nonneg ht (hp i)
  constructor
  · have hprod := one_add_sum_le_product Finset.univ (fun i ↦ p i / t)
      (fun i _ ↦ div_nonneg (hp i) ht.le)
    simp only [← Finset.sum_div, hsum] at hprod
    have hfactor : ∀ i, t / (t + p i) = (1 + p i / t)⁻¹ := by
      intro i
      field_simp
    simp_rw [hfactor]
    rw [Finset.prod_inv_distrib]
    have hpos : 0 < ∏ i, (1 + p i / t) :=
      Finset.prod_pos (fun i _ ↦ by have := hp i; positivity)
    have hbase : (1 + 1 / t)⁻¹ = t / (1 + t) := by field_simp; ring
    have h := one_div_le_one_div_of_le (by positivity : 0 < 1 + 1 / t) hprod
    simp only [one_div] at h
    simp only [one_div] at hbase
    rw [hbase] at h
    linarith
  · let q : ι → ℝ := fun i ↦ if i = x then 1 else 0
    have hq : ∀ i, 0 ≤ q i := by intro i; simp only [q]; split_ifs <;> norm_num
    have hqi : ∀ i, 0 < t + q i := fun i ↦ add_pos_of_pos_of_nonneg ht (hq i)
    have htan := reciprocal_product_tangent (fun i ↦ t + q i)
      (fun i ↦ t + p i) hqi hpi
    have hvertex : ∏ i, t / (t + q i) = t / (1 + t) := by
      rw [Finset.prod_eq_single x]
      · simp [q, add_comm]
      · intro i _ hi
        simp [q, hi, ht.ne']
      · simp
    have hsumq : ∑ i, (t + p i - (t + q i)) / (t + q i) =
        (1 - p x) / (t * (1 + t)) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
      have he : ∀ i ∈ Finset.univ.erase x,
          (t + p i - (t + q i)) / (t + q i) = p i / t := by
        intro i hi
        have hix : i ≠ x := (Finset.mem_erase.mp hi).1
        simp [q, hix]
      rw [Finset.sum_congr rfl he, ← Finset.sum_div]
      have hsp : ∑ i ∈ Finset.univ.erase x, p i = 1 - p x := by
        have h := Finset.sum_erase_add Finset.univ p (Finset.mem_univ x)
        rw [hsum] at h
        linarith
      rw [hsp]
      simp only [q, ite_eq_left rfl]
      field_simp
      ring
    rw [hsumq] at htan
    have hmul := mul_le_mul_of_nonneg_left htan (div_nonneg ht.le ht1.le)
    have heq : t / (1 + t) * ∏ i, (t + q i) / (t + p i) =
        ∏ i, t / (t + p i) := by
      rw [← hvertex, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      field_simp [(hqi i).ne', (hpi i).ne']
    rw [heq] at hmul
    have halg : t / (1 + t) * (1 - (1 - p x) / (t * (1 + t))) =
        t / (1 + t) - (1 - p x) / (1 + t)^2 := by
      field_simp
    rw [halg] at hmul
    linarith

theorem spectral_prob {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (htr : A.trace = 1) :
    (∀ i, 0 ≤ hA.isHermitian.eigenvalues i) ∧
      ∑ i, hA.isHermitian.eigenvalues i = 1 := by
  refine ⟨hA.eigenvalues_nonneg, ?_⟩
  have h := hA.isHermitian.trace_eq_sum_eigenvalues
  rw [htr] at h
  have hre := congrArg Complex.re h
  rw [Complex.one_re, Complex.re_sum] at hre
  simpa using hre.symm

theorem kernel_eq_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    subentropyKernel A t =
      subentropyKernel (diagonal (fun i ↦ (hA.eigenvalues i : ℂ))) t := by
  unfold subentropyKernel
  rw [det_spectral hA]
  have hd : (1 : Matrix ι ι ℂ) + (t⁻¹ : ℝ) • diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) =
      diagonal (fun i ↦ ((1 + t⁻¹ * hA.eigenvalues i : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
    · simp [h]
  rw [hd, Matrix.det_diagonal]

private theorem positive_determinant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (t : ℝ) (ht : 0 < t) :
    0 < (1 + (t⁻¹ : ℝ) • A).det.re := by
  rw [det_spectral hA.isHermitian, ← Complex.ofReal_prod, Complex.ofReal_re]
  apply Finset.prod_pos
  intro i _
  have hi := hA.eigenvalues_nonneg i
  positivity

private theorem kernel_continuousOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    ContinuousOn (subentropyKernel A) (Ioi 0) := by
  intro t ht
  unfold subentropyKernel
  have htpos : 0 < t := ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  have ht1 : 1 + t ≠ 0 := by positivity
  have hden : (1 + (t⁻¹ : ℝ) • A).det.re ≠ 0 := (positive_determinant hA t ht).ne'
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := assumption)

/-- On every density matrix the kernel is nonnegative and is dominated by the
same integrable inverse-square function, independently of dimension. -/
theorem density_kernel_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (htr : A.trace = 1)
    (t : ℝ) (ht : 0 < t) :
    0 ≤ subentropyKernel A t ∧ subentropyKernel A t ≤ 1 / (1 + t)^2 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have hz : A.trace = 0 := by simp [Matrix.trace]
    exact False.elim (zero_ne_one (hz.symm.trans htr))
  | inr h =>
    let x : ι := Classical.choice h
    obtain ⟨hp, hsum⟩ := spectral_prob hA htr
    rw [kernel_eq_spectral hA.isHermitian]
    obtain ⟨hlo, hhi⟩ := classical_kernel_bounds _ hp hsum x t ht
    refine ⟨hlo, hhi.trans ?_⟩
    exact div_le_div_of_nonneg_right (by linarith [hp x]) (sq_nonneg (1 + t))

/-- The determinant integral is absolutely integrable on every density matrix. -/
theorem integrable_subentropy_kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (htr : A.trace = 1) :
    IntegrableOn (subentropyKernel A) (Ioi 0) := by
  have hb := (inverse_power 1 (by norm_num) 0).1
  have hbound : IntegrableOn (fun t : ℝ ↦ 1 / (1 + t)^2) (Ioi 0) := by
    simpa [add_comm] using hb
  refine hbound.mono' ((kernel_continuousOn hA).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  obtain ⟨hlo, hhi⟩ := density_kernel_bounds hA htr t ht
  simpa [Real.norm_eq_abs, abs_of_nonneg hlo] using hhi

/-- The determinant-integral subentropy is continuous on all positive trace-one
matrices, including the boundary with zero or repeated eigenvalues. -/
theorem continuousOn_matrixSubentropy {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ContinuousOn (@matrixSubentropy ι _ _) {A | A.PosSemidef ∧ A.trace = 1} := by
  let : FirstCountableTopology (Matrix ι ι ℂ) := inferInstanceAs
    (FirstCountableTopology (ι → ι → ℂ))
  apply continuousOn_of_dominated (bound := fun t : ℝ ↦ 1 / (1 + t)^2)
  · intro A hA
    exact (integrable_subentropy_kernel hA.1 hA.2).1
  · intro A hA
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨hlo, hhi⟩ := density_kernel_bounds hA.1 hA.2 t ht
    simpa [Real.norm_eq_abs, abs_of_nonneg hlo] using hhi
  · simpa only [IntegrableOn, Nat.reduceAdd, add_comm] using (inverse_power 1 (by norm_num) 0).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro A hA
    unfold subentropyKernel
    have hd := (positive_determinant hA.1 t ht).ne'
    apply ContinuousAt.continuousWithinAt
    fun_prop

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The reciprocal determinant integrand in the paper’s formula for subentropy. -/
@[expose] def determinantIntegrand (A : Matrix D D ℂ) (t : ℝ) : ℝ :=
  (1 / (1 + t) - 1 / (1 + t • A).det.re) / t^2

/-- The determinant in the real-valued integrand is positive real, even
when the density matrix itself has a kernel. -/
theorem determinant_positive_real (A : Matrix D D ℂ) (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ∃ r : ℝ, 0 < r ∧ (1 + t • A).det = (r : ℂ) := by
  refine ⟨∏ i, (1 + t * hA.isHermitian.eigenvalues i), ?_, ?_⟩
  · exact Finset.prod_pos fun i _ ↦ add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg ht (hA.eigenvalues_nonneg i))
  · rw [det_spectral hA.isHermitian, Complex.ofReal_prod]

theorem reciprocal_determinant_integral (A : Matrix D D ℂ) (hA : A.PosSemidef) (ht : A.trace = 1) :
    IntegrableOn (determinantIntegrand A) (Ioi 0) ∧
      matrixSubentropy A = ∫ t in Ioi (0 : ℝ), determinantIntegrand A t := by
  have he (t : ℝ) (ht' : t ∈ Ioi 0) :
      (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) • subentropyKernel A (t ^ (-1 : ℝ)) =
        determinantIntegrand A t := by
    rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg ht'.le,
      Real.rpow_two, Real.rpow_neg_one]
    have hfirst : t⁻¹ / (1 + t⁻¹) = 1 / (1 + t) := by
      field_simp [ht'.ne']; ring
    simp only [subentropyKernel, inv_inv, determinantIntegrand, hfirst, abs_neg, abs_one,
      one_mul, mul_one, smul_eq_mul, div_eq_mul_inv, mul_comm]
  refine ⟨((integrableOn_Ioi_comp_rpow_iff (subentropyKernel A) (p := -1) (by norm_num)).mpr
    (integrable_subentropy_kernel hA ht)).congr_fun he measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he,
    integral_comp_rpow_Ioi _ (by norm_num : (-1 : ℝ) ≠ 0)]
  rfl

end Papers.arxiv_2611_30220.Representations
