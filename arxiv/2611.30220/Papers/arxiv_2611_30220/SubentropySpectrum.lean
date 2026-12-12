/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.SubentropyIntegral
public import Mathlib.Geometry.Convex.ConvexSpace.Module
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# The continuous extension of the spectral formula

Adapted for arXiv:2611.30220v1 from the author's companion and the Apache-2.0 subentropy
proofs of the Omega Institute, revision `d3e1e931e66ad4a3f54c95ef96cf723edcd7e792`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Representations

open Matrix MeasureTheory Set Filter Polynomial
open scoped BigOperators Topology ComplexOrder

open Convexity in
/-- The affine map sending a point of the real standard simplex to its coordinate weights. -/
@[expose] def simplexCoordinates (ι : Type*) :
    ConvexSpace.AffineMap ℝ (StdSimplex ℝ ι) (ι → ℝ) where
  toFun w := w.weights
  isAffineMap_toFun.map_sConvexComb w := by
    change (⇑w.sConvexComb.weights : ι → ℝ) = iConvexComb w (fun p ↦ (p.weights : ι → ℝ))
    rw [StdSimplex.weights_sConvexComb, iConvexComb_eq_sum]
    ext i
    simp [Finsupp.sum, Finset.sum_apply]

/-- The coordinate functions in the standard simplex are the normalized nonnegative weights. -/
theorem mem_simplexWeights {ι : Type*} [Fintype ι] {p : ι → ℝ} :
    p ∈ Set.range (simplexCoordinates ι) ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := by
  change p ∈ Set.range (fun w : Convexity.StdSimplex ℝ ι ↦ (w.weights : ι → ℝ)) ↔ _
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]

/-- The spectrum of a density matrix belongs to the coordinate image of the standard simplex. -/
theorem spectral_mem_simplexWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (ht : A.trace = 1) :
    hA.isHermitian.eigenvalues ∈ Set.range (simplexCoordinates ι) :=
  mem_simplexWeights.mpr (spectral_prob hA ht)

/-- The subentropy of the diagonal matrix with entries `p`. -/
@[expose] def classicalSubentropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) : ℝ := matrixSubentropy (diagonal (fun i ↦ (p i : ℂ)))

theorem diagonal_density {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : p ∈ Set.range (simplexCoordinates ι)) :
    (diagonal (fun i ↦ (p i : ℂ))).PosSemidef ∧
      (diagonal (fun i ↦ (p i : ℂ))).trace = 1 := by
  refine ⟨Matrix.PosSemidef.diagonal (fun i ↦ by
    simpa [Complex.le_def] using (mem_simplexWeights.mp hp).1 i), ?_⟩
  rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, (mem_simplexWeights.mp hp).2, Complex.ofReal_one]

/-- The residue coefficient in the simple-spectrum subentropy formula. -/
def spectralCoefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (i : ι) : ℝ :=
  p i ^ Fintype.card ι / ∏ j ∈ Finset.univ.erase i, (p i - p j)

private def defectPolynomial {ι : Type*} [Fintype ι]
    (p : ι → ℝ) : ℝ[X] :=
  Lagrange.nodal Finset.univ (fun i ↦ -p i) - X ^ Fintype.card ι

private theorem degree_defect_lt {ι : Type*} [Fintype ι]
    (p : ι → ℝ) : (defectPolynomial p).degree < Fintype.card ι := by
  have hdeg : (Lagrange.nodal Finset.univ (fun i ↦ -p i)).degree =
      (X ^ Fintype.card ι : ℝ[X]).degree := by simp
  have h := Polynomial.degree_sub_lt_left hdeg
    (Lagrange.nodal_ne_zero (s := Finset.univ) (v := fun i ↦ -p i))
    (show (Lagrange.nodal Finset.univ (fun i ↦ -p i)).leadingCoeff =
      (X ^ Fintype.card ι : ℝ[X]).leadingCoeff by
      rw [(Lagrange.nodal_monic (s := Finset.univ) (v := fun i ↦ -p i)).leadingCoeff,
        (monic_X_pow _).leadingCoeff])
  simpa [defectPolynomial] using h

private theorem negated_residue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (i : ι) :
    (-( -p i) ^ Fintype.card ι) /
        (∏ j ∈ Finset.univ.erase i, (-p i - -p j)) = spectralCoefficient p i := by
  have hc : Fintype.card ι = (Finset.univ.erase i).card + 1 := by
    simpa using (Finset.card_erase_add_one (Finset.mem_univ i)).symm
  have hn : -(-p i) ^ Fintype.card ι =
      (-1 : ℝ) ^ (Finset.univ.erase i).card * p i ^ Fintype.card ι := by
    rw [neg_pow, hc, pow_succ]
    ring
  have hd : (∏ j ∈ Finset.univ.erase i, (-p i - -p j)) =
      (-1 : ℝ) ^ (Finset.univ.erase i).card *
        ∏ j ∈ Finset.univ.erase i, (p i - p j) := by
    calc
      _ = ∏ j ∈ Finset.univ.erase i, (-1 : ℝ) * (p i - p j) := by
        apply Finset.prod_congr rfl
        intro j _
        ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [hn, hd, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))]
  rfl

private theorem defect_at_node {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (i : ι) :
    (defectPolynomial p).eval (-p i) = -(-p i) ^ Fintype.card ι := by
  rw [defectPolynomial, Polynomial.eval_sub,
    Lagrange.eval_nodal_at_node (v := fun j ↦ -p j) (Finset.mem_univ i)]
  simp

private theorem residue_polynomial_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hpinj : Function.Injective p) :
    defectPolynomial p =
      ∑ i, C (spectralCoefficient p i) *
        (∏ j ∈ Finset.univ.erase i, (X + C (p j))) := by
  have hinj : Set.InjOn (fun i ↦ -p i) (Finset.univ : Finset ι) := by
    intro i _ j _ h
    exact hpinj (neg_injective h)
  rw [Lagrange.eq_interpolate hinj (degree_defect_lt p), Lagrange.interpolate_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [defect_at_node, negated_residue]
  simp only [map_neg, sub_neg_eq_add]

private theorem residue_sum {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p : ι → ℝ) (hpinj : Function.Injective p) :
    ∑ i, spectralCoefficient p i = ∑ i, p i := by
  have hinj : Set.InjOn (fun i ↦ -p i) (Finset.univ : Finset ι) := by
    intro i _ j _ h
    exact hpinj (neg_injective h)
  have h := Lagrange.coeff_eq_sum hinj (degree_defect_lt p)
  simp_rw [defect_at_node, negated_residue] at h
  rw [← h]
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  have hcoeff := Polynomial.prod_X_sub_C_coeff_card_pred Finset.univ
    (fun i ↦ -p i) (by simpa using hn)
  simp only [defectPolynomial, Polynomial.coeff_sub, Lagrange.nodal]
  rw [hcoeff]
  simp only [Finset.sum_neg_distrib, neg_neg]
  rw [Polynomial.coeff_X_pow]
  simp [show Fintype.card ι - 1 ≠ Fintype.card ι by omega]

private theorem kernel_partial_fractions {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) (hpinj : Function.Injective p)
    (t : ℝ) (ht : 0 < t) :
    subentropyKernel (diagonal (fun i ↦ (p i : ℂ))) t =
      ∑ i, spectralCoefficient p i * (1 / (t + p i) - 1 / (t + 1)) := by
  have htp : ∀ i, t + p i ≠ 0 := fun i ↦ (add_pos ht (hp i)).ne'
  have hprod : (∏ i, (t + p i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ htp i)
  have heval := congrArg (Polynomial.eval t) (residue_polynomial_identity p hpinj)
  simp only [defectPolynomial, Lagrange.nodal, Polynomial.eval_sub, Polynomial.eval_prod,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    sub_neg_eq_add, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add] at heval
  have hratio (i : ι) :
      (∏ j ∈ Finset.univ.erase i, (t + p j)) / (∏ j, (t + p j)) =
        1 / (t + p i) := by
    apply (div_eq_div_iff hprod (htp i)).mpr
    simpa [mul_comm] using
      (Finset.mul_prod_erase Finset.univ (fun j ↦ t + p j) (Finset.mem_univ i))
  have hdiv := congrArg (fun a : ℝ ↦ a / (∏ i, (t + p i))) heval
  rw [sub_div, div_self hprod, Finset.sum_div] at hdiv
  simp_rw [mul_div_assoc, hratio, mul_one_div] at hdiv
  have hr : ∑ i, spectralCoefficient p i = 1 := (residue_sum p hpinj).trans hsum
  have heq : (∑ i, spectralCoefficient p i * (1 / (t + p i) - 1 / (t + 1))) =
      (∑ i, spectralCoefficient p i / (t + p i)) - 1 / (t + 1) := by
    simp_rw [mul_sub, mul_one_div]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hr]
  rw [kernel_diagonal p t ht.ne', heq]
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  rw [← hdiv]
  have hbase : t / (1 + t) = 1 - 1 / (t + 1) := by
    field_simp [show 1 + t ≠ 0 by linarith, show t + 1 ≠ 0 by linarith]
    ring
  rw [hbase]
  ring

/-- For positive distinct probabilities, the determinant integral is the
finite spectral formula, with the exponent equal to the full cardinality. -/
theorem matrixSubentropy_diagonal_eq_distinct_formula
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1)
    (hpinj : Function.Injective p) :
    matrixSubentropy (diagonal (fun i ↦ (p i : ℂ))) =
      -(∑ i, p i ^ Fintype.card ι * Real.log (p i) /
        (∏ j ∈ Finset.univ.erase i, (p i - p j))) := by
  have hi : Nonempty ι := by
    by_contra he
    have : IsEmpty ι := not_nonempty_iff.mp he
    simp at hsum
  have : Nonempty ι := hi
  have hle (i : ι) : p i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ (hp j).le) (Finset.mem_univ i)
  have hrec (i : ι) := ordered_reciprocal_difference (p i) 1 (hp i) (hle i)
  unfold matrixSubentropy
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun t ht ↦ kernel_partial_fractions p hp hsum hpinj t ht)]
  rw [integral_finsetSum _ (fun i _ ↦ (hrec i).1.const_mul (spectralCoefficient p i))]
  calc
    _ = ∑ i, spectralCoefficient p i * (Real.log 1 - Real.log (p i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul, (hrec i).2]
    _ = _ := by simp [spectralCoefficient, div_mul_eq_mul_div]

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Probability spectra with strictly positive, pairwise distinct coordinates. -/
@[expose] def simpleSpectra (D : Type*) [Fintype D] : Set (D → ℝ) :=
  {p | (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧ Function.Injective p}

/-- The spectral expression for subentropy on positive, pairwise distinct eigenvalues. -/
@[expose] def spectralExpression (p : D → ℝ) : ℝ :=
  -(∑ i, p i ^ Fintype.card D * Real.log (p i) / (∏ j ∈ Finset.univ.erase i, (p i - p j)))

omit [DecidableEq D] in
private theorem positive_simple_spectrum [Nonempty D] : (simpleSpectra D).Nonempty := by
  let w (i : D) : ℝ := ((Fintype.equivFin D i).val : ℝ) + 1
  have hw (i : D) : 0 < w i := by dsimp [w]; positivity
  have hsum : 0 < ∑ i, w i := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  refine ⟨fun i ↦ w i / ∑ j, w j, fun i ↦ div_pos (hw i) hsum, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hsum.ne']
  · intro i j hij
    have he := (div_left_inj₀ hsum.ne').mp hij
    apply (Fintype.equivFin D).injective
    apply Fin.ext
    exact_mod_cast (add_right_cancel he :
      ((Fintype.equivFin D i).val : ℝ) = ((Fintype.equivFin D j).val : ℝ))

omit [DecidableEq D] in
/-- Every normalized spectrum is approached by strictly positive spectra
with pairwise distinct entries, including at the boundary of the simplex. -/
theorem mem_closure_simple_spectra (p : D → ℝ) (hp : p ∈ Set.range (simplexCoordinates D)) :
    p ∈ closure (simpleSpectra D) := by
  classical
  obtain ⟨hp₀, hp₁⟩ := mem_simplexWeights.mp hp
  have : Nonempty D := by
    by_contra! he
    have : IsEmpty D := he
    simp at hp₁
  obtain ⟨q, hqpos, hqsum, hqinj⟩ := positive_simple_spectrum (D := D)
  let v (t : ℝ) (i : D) := (1 - t) * p i + t * q i
  have hc : Continuous v := by unfold v; fun_prop
  have hv : Tendsto v (𝓝[>] 0) (𝓝 p) := by
    have h : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := hc.continuousAt.continuousWithinAt
    simpa [v] using h
  apply mem_closure_of_tendsto hv
  have hsep (i j : D) : ∀ᶠ t in 𝓝[>] (0 : ℝ), i ≠ j → v t i ≠ v t j := by
    by_cases hij : p i = p j
    · filter_upwards [self_mem_nhdsWithin] with t ht hne he
      have h : t * q i = t * q j := by simpa only [v, hij, add_right_inj] using he
      exact hne (hqinj (mul_left_cancel₀ (ne_of_gt ht) h))
    · have ho : IsOpen {t | v t i ≠ v t j} :=
        isOpen_ne_fun ((continuous_apply i).comp hc) ((continuous_apply j).comp hc)
      have hm := ho.mem_nhds (x := 0) (by simpa [v] using hij)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hm] with t ht _
      exact ht
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j : D, i ≠ j → v t i ≠ v t j :=
    eventually_all.mpr fun i ↦ eventually_all.mpr (hsep i)
  have hsmall : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hsmall, hall] with t ht hlt hsep'
  refine ⟨fun i ↦ add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hlt.le) (hp₀ i))
    (mul_pos ht (hqpos i)), ?_, ?_⟩
  · simp [v, Finset.sum_add_distrib, ← Finset.mul_sum, hp₁, hqsum]
  · intro i j he
    exact of_not_not fun h ↦ hsep' i j h he

theorem spectral_expression_extension (p : D → ℝ) (hp : p ∈ Set.range (simplexCoordinates D)) :
    p ∈ closure (simpleSpectra D) ∧
      Tendsto spectralExpression (𝓝[simpleSpectra D] p) (𝓝 (classicalSubentropy p)) := by
  refine ⟨mem_closure_simple_spectra p hp, ?_⟩
  have hd : Continuous (fun q : D → ℝ ↦ diagonal (fun i ↦ (q i : ℂ))) := by fun_prop
  have hc : ContinuousOn (classicalSubentropy (ι := D)) (Set.range (simplexCoordinates D)) :=
    continuousOn_matrixSubentropy.comp hd.continuousOn (fun _ hq ↦ diagonal_density hq)
  have hs : simpleSpectra D ⊆ Set.range (simplexCoordinates D) :=
    fun q hq ↦ mem_simplexWeights.mpr ⟨fun i ↦ (hq.1 i).le, hq.2.1⟩
  apply ((hc p hp).mono hs).congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact matrixSubentropy_diagonal_eq_distinct_formula q hq.1 hq.2.1 hq.2.2

/-- Integrating after diagonalization preserves subentropy. -/
theorem subentropy_of_spectrum {A : Matrix D D ℂ} (hA : A.IsHermitian) :
    matrixSubentropy A = classicalSubentropy hA.eigenvalues := by
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ kernel_eq_spectral hA t

theorem spectral_expression_at_state {A : Matrix D D ℂ} (hA : A.PosSemidef) (ht : A.trace = 1) :
    hA.isHermitian.eigenvalues ∈ closure (simpleSpectra D) ∧
      Tendsto spectralExpression (𝓝[simpleSpectra D] hA.isHermitian.eigenvalues)
        (𝓝 (matrixSubentropy A)) := by
  rw [subentropy_of_spectrum hA.isHermitian]
  exact spectral_expression_extension _ (spectral_mem_simplexWeights hA ht)

end Papers.arxiv_2611_30220.Representations
