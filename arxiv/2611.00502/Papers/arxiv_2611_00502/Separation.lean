/-
Copyright (c) 2026 Bortlesboat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bortlesboat
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Cotton, "Non-Convex Market Makers:
   Coherence without Convexity, Friction, and Parallel Composition", arXiv:2611.00502 (v1),
   https://arxiv.org/abs/2611.00502. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.EReal.Operations
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance

/-!
# Inconsistency is arbitrage, and accessible arbitrage

This file formalizes Section 8 ("Inconsistency is arbitrage", TeX lines 684-780) and the
Principle of Section 9 ("accessible arbitrage", TeX lines 882-938) of Peter Cotton, *Non-Convex
Market Makers: Coherence without Convexity, Friction, and Parallel Composition*
(arXiv:2611.00502v1).

## Main definitions

* `SecondMomentQuotesRealizable`, `secondMomentGaussian`, `psdBundle`, `productBundleCost`,
  `productBundlePayoff`: the setting of Proposition 10.
* `infPairingOn`, `IsSeparatingPortfolio`: the separation certificate of Proposition 11.
* `secondMomentPayoff`, `frobeniusVec`, `frobeniusMatrix`: Proposition 10 inside
  Proposition 11, with the matrices of `Fin n` read as vectors of
  `EuclideanSpace ℝ (Fin n × Fin n)` (Frobenius pairing).
* `ArbitrageMarket`, `SearchProcedure`, `erealExpectation`, `ArbitrageMarket.guaranteedProfit`,
  `ArbitrageMarket.coherentSet`, `ArbitrageMarket.frictionalCoherentSet`,
  `ArbitrageMarket.accessibleCoherentSet`: the Principle of accessible arbitrage.

## Main results

* `secondMomentQuotesRealizable_iff_posSemidef` (**Proposition 10**, realizability): the quotes
  admit a joint distribution iff `P ⪰ 0`; `secondMomentGaussian_isWitness`: the Gaussian with
  covariance `P` witnesses sufficiency.
* `psdBundle_sureProfit`, `exists_minEigenvector_of_not_posSemidef`,
  `quoteInconsistency_sureProfit` (**Proposition 10**, arbitrage): the eigenvector bundle costs
  `λ_min < 0`, pays `(wᵀ x)² ≥ 0`, and earns at least `|λ_min|` in every outcome.
* `quotedPairs_three_eq_edgeSet_cycleGraph` (**Proposition 10**, the triangle remark).
* `exists_separatingPortfolio`, `IsSeparatingPortfolio.sureProfit`,
  `separatingPortfolio_sureProfit` (**Proposition 11**, arbitrage is separation).
* `separatingPortfolio_sureProfit_image`, `separatingPortfolio_sureProfit_image_of_finite`,
  `separatingPortfolio_image_counterexample` (**Proposition 11**, image under a linear security
  map: a separating functional exists when the image is closed, for instance with finitely many
  outcomes, and can fail to exist otherwise).
* `closedConvexHull_range_secondMomentPayoff`, `frobeniusVec_mem_closedConvexHull_iff`,
  `psdBundle_isSeparatingPortfolio` (**Proposition 11**: Proposition 10 is the instance
  `K = {P ⪰ 0}`).
* `localSeparation_sureProfit_rate`, `localSeparation_sureProfit` (**Proposition 11**, the local
  statement for nonlinear makers: a separating margin above `f ‖y‖` gives a sure profit for small
  trades) and `localSeparation_not_sureProfit`, `localSeparation_not_sureProfit_of_worst`,
  `localTrade_loss_of_margin_lt_fee` (a margin below `f ‖y‖` is suppressed: small trades are not
  sure profits).
* `accessibleArbitrage_principle` (**Principle**, `K ⊆ K_f ⊆ K_{𝒜,f}`),
  `zero_le_iSup_expectedValue_of_isNull` and `mem_accessibleCoherentSet_iff_of_isNull` (the null
  procedure makes the supremum at least zero), `guaranteedProfit_nonpos_of_mem` and
  `mem_frictionalCoherentSet_iff` (on `K_f` every guaranteed profit `V_f(π; x)` is nonpositive,
  and with finitely many outcomes this characterizes `K_f`).

## Implementation notes

* `K` and `K_f` are defined by the absence of a sure profit in the convention of Section 2, a
  profit strictly positive in every outcome. With infinitely many outcomes this is stronger than
  `∀ π, V_f(π; x) ≤ 0` (see the example after `positiveOutcomeMarket`).
* Infima over `K` and over outcomes are taken in `EReal`, so an empty or unbounded family never
  produces a junk real value.
* The expectation of an extended-real random variable (`erealExpectation`) is the lower Lebesgue
  integral of its positive part minus that of its negative part; it is the Bochner integral for
  integrable real random variables (`erealExpectation_coe`). No integrability hypothesis is needed
  for the Principle: on `K_f` the positive part vanishes, so the convention `⊤ - ⊤ = ⊥` is never
  used there.
* Matrices of `Fin n` are read as vectors of `EuclideanSpace ℝ (Fin n × Fin n)`, whose inner
  product is the trace (Frobenius) pairing, to place Proposition 10 inside Proposition 11.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2611_00502

open Set MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace ENNReal NNReal Topology

/-! ### Proposition 10: second-moment quotes -/

section Proposition10

variable {n : ℕ}

/-- **Proposition 10** (setting): the quotes `P i j` of the securities paying the products
`x i * x j` of `n` unrestricted real random variables *admit a joint distribution* if some
probability measure on `Fin n → ℝ` makes every product `x i * x j` integrable with mean
`P i j`. -/
def SecondMomentQuotesRealizable (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ μ : Measure (Fin n → ℝ), IsProbabilityMeasure μ ∧
    ∀ i j, Integrable (fun x : Fin n → ℝ ↦ x i * x j) μ ∧ ∫ x, x i * x j ∂μ = P i j

/-- **Proposition 10** (the Gaussian witness): the centered Gaussian with covariance `P`,
Mathlib's `multivariateGaussian 0 P` on `EuclideanSpace ℝ (Fin n)` read in coordinates. -/
def secondMomentGaussian (P : Matrix (Fin n) (Fin n) ℝ) : Measure (Fin n → ℝ) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P).map WithLp.ofLp

/-- The Gaussian witness is a probability measure. -/
instance (P : Matrix (Fin n) (Fin n) ℝ) : IsProbabilityMeasure (secondMomentGaussian P) := by
  rw [secondMomentGaussian]
  infer_instance

/-- Second moments of the centered multivariate Gaussian on `EuclideanSpace ℝ (Fin n)`. -/
private theorem secondMoment_multivariateGaussian {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (i j : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P) ∧
      ∫ x, x i * x j ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P) = P i j := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P with hμ
  have hmem : ∀ k, MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x k) 2 μ :=
    fun k ↦ (IsGaussian.memLp_two_id (μ := μ)).eval_piLp k
  have hmean : ∀ k, ∫ x, x k ∂μ = 0 := by
    intro k
    rw [← eval_integral_piLp (fun l ↦ (hmem l).integrable one_le_two) k, hμ,
      integral_id_multivariateGaussian]
    rfl
  refine ⟨(hmem i).integrable_mul (hmem j), ?_⟩
  have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin n))) hP i j
  rw [covariance_eq_sub (hmem i) (hmem j), hmean i, hmean j, mul_zero, sub_zero] at hcov
  exact hcov

/-- **Proposition 10** (a Gaussian with covariance `P` witnesses sufficiency): for `P ⪰ 0`,
`secondMomentGaussian P` is a Gaussian probability measure whose coordinates have covariances
`P i j`, and every product `x i * x j` is integrable with mean `P i j`. -/
theorem secondMomentGaussian_isWitness {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) :
    IsGaussian (secondMomentGaussian P) ∧ ∀ i j,
      cov[fun x ↦ x i, fun x ↦ x j; secondMomentGaussian P] = P i j ∧
      Integrable (fun x : Fin n → ℝ ↦ x i * x j) (secondMomentGaussian P) ∧
      ∫ x, x i * x j ∂(secondMomentGaussian P) = P i j := by
  have hmeas : AEMeasurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P) := by fun_prop
  have hcont : ∀ k, Continuous fun x : Fin n → ℝ ↦ x k := fun k ↦ continuous_apply k
  have hprod : ∀ i j, Continuous fun x : Fin n → ℝ ↦ x i * x j :=
    fun i j ↦ (hcont i).mul (hcont j)
  refine ⟨isGaussian_map_equiv (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℝ),
    fun i j ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [secondMomentGaussian, covariance_map (hcont i).aestronglyMeasurable
      (hcont j).aestronglyMeasurable hmeas]
    exact covariance_eval_multivariateGaussian hP i j
  · rw [secondMomentGaussian, integrable_map_measure (hprod i j).aestronglyMeasurable hmeas]
    exact (secondMoment_multivariateGaussian hP i j).1
  · rw [secondMomentGaussian, integral_map hmeas (hprod i j).aestronglyMeasurable]
    exact (secondMoment_multivariateGaussian hP i j).2

/-- **Proposition 10** (sufficiency): positive semidefinite quotes admit a joint distribution,
the Gaussian with covariance `P`. -/
theorem secondMomentQuotesRealizable_of_posSemidef {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) : SecondMomentQuotesRealizable P :=
  ⟨secondMomentGaussian P, inferInstance, fun i j ↦
    ((secondMomentGaussian_isWitness hP).2 i j).2⟩

/-- **Proposition 10** (necessity): quotes that admit a joint distribution form a positive
semidefinite matrix, since `wᵀ P w = E[(wᵀ x)²] ≥ 0`. -/
theorem SecondMomentQuotesRealizable.posSemidef {P : Matrix (Fin n) (Fin n) ℝ}
    (h : SecondMomentQuotesRealizable P) : P.PosSemidef := by
  obtain ⟨μ, -, hμ⟩ := h
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun w ↦ ?_⟩
  · refine Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j ↦ ?_)
    rw [← (hμ i j).2, ← (hμ j i).2]
    simp_rw [mul_comm]
  · have hint : ∀ i j, Integrable (fun x : Fin n → ℝ ↦ w i * w j * (x i * x j)) μ :=
      fun i j ↦ (hμ i j).1.const_mul _
    have hexp : star w ⬝ᵥ (P *ᵥ w) = ∫ x, (∑ i, w i * x i) ^ 2 ∂μ := by
      calc star w ⬝ᵥ (P *ᵥ w) = ∑ i, ∑ j, w i * w j * ∫ x, x i * x j ∂μ := by
            simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [(hμ i j).2]
            ring
        _ = ∫ x, ∑ i, ∑ j, w i * w j * (x i * x j) ∂μ := by
            rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_finsetSum _ fun j _ ↦ hint i j]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [integral_const_mul]
        _ = ∫ x, (∑ i, w i * x i) ^ 2 ∂μ := by
            congr 1
            ext x
            rw [sq, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
    rw [hexp]
    exact integral_nonneg fun x ↦ sq_nonneg _

/-- **Proposition 10** (realizability): the quotes `P` of the product securities admit a joint
distribution iff `P ⪰ 0`. Symmetry and the unit diagonal of the paper are not needed: symmetry is
part of `Matrix.PosSemidef` and follows from realizability. -/
theorem secondMomentQuotesRealizable_iff_posSemidef {P : Matrix (Fin n) (Fin n) ℝ} :
    SecondMomentQuotesRealizable P ↔ P.PosSemidef :=
  ⟨SecondMomentQuotesRealizable.posSemidef, secondMomentQuotesRealizable_of_posSemidef⟩

/-- **Proposition 10** (the arbitrage bundle): the number of units of the product security
`i j` bought, `w i ^ 2` for the diagonal security `i i` and `2 w i w j` for `i < j`. The entries
with `i > j` vanish, since the security `i j` with `i > j` is the security `j i`. -/
def psdBundle (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then w i ^ 2 else if i < j then 2 * w i * w j else 0

/-- The cost `∑ b i j * P i j` of a bundle of `b i j` units of the product securities at the
fixed linear quotes `P` (Proposition 10). -/
def productBundleCost (b : Fin n → Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, b i j * P i j

/-- The payoff `∑ b i j * x i * x j` of a bundle of `b i j` units of the product securities
when the random variables take the values `x` (Proposition 10). -/
def productBundlePayoff (b : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, b i j * (x i * x j)

/-- Against a symmetric matrix `Z`, the bundle `psdBundle w` is worth the quadratic form
`wᵀ Z w`. -/
theorem sum_psdBundle_mul_of_isSymm {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsSymm)
    (w : Fin n → ℝ) : ∑ i, ∑ j, psdBundle w i j * Z i j = w ⬝ᵥ (Z *ᵥ w) := by
  have key : ∀ i j, psdBundle w i j * Z i j + psdBundle w j i * Z j i =
      2 * (w i * w j * Z i j) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [psdBundle, h.ne, h.ne', h, not_lt_of_gt h, ↓reduceIte, hZ.apply i j]
      ring
    · simp only [psdBundle, ↓reduceIte]
      ring
    · simp only [psdBundle, h.ne, h.ne', h, not_lt_of_gt h, ↓reduceIte, hZ.apply i j]
      ring
  have hsum : 2 * ∑ i, ∑ j, psdBundle w i j * Z i j = 2 * ∑ i, ∑ j, w i * w j * Z i j := by
    calc 2 * ∑ i, ∑ j, psdBundle w i j * Z i j
        = ∑ i, ∑ j, psdBundle w i j * Z i j + ∑ i, ∑ j, psdBundle w j i * Z j i := by
          rw [Finset.sum_comm (f := fun i j ↦ psdBundle w j i * Z j i)]
          ring
      _ = ∑ i, ∑ j, (psdBundle w i j * Z i j + psdBundle w j i * Z j i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
      _ = 2 * ∑ i, ∑ j, w i * w j * Z i j := by
          simp_rw [key, Finset.mul_sum]
  have h2 : ∑ i, ∑ j, psdBundle w i j * Z i j = ∑ i, ∑ j, w i * w j * Z i j := by
    linarith
  rw [h2]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Proposition 10**: for symmetric quotes `P` the bundle costs `wᵀ P w`. -/
theorem productBundleCost_psdBundle {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (w : Fin n → ℝ) :
    productBundleCost (psdBundle w) P = w ⬝ᵥ (P *ᵥ w) :=
  sum_psdBundle_mul_of_isSymm hP w

/-- **Proposition 10**: the bundle pays `(wᵀ x)²` when the random variables take the values
`x`. -/
theorem productBundlePayoff_psdBundle (w x : Fin n → ℝ) :
    productBundlePayoff (psdBundle w) x = (w ⬝ᵥ x) ^ 2 := by
  have hZ : (Matrix.vecMulVec x x).IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ by simp only [Matrix.vecMulVec_apply, mul_comm]
  have h := sum_psdBundle_mul_of_isSymm hZ w
  simp only [Matrix.vecMulVec_apply] at h
  have e : (w ⬝ᵥ x) ^ 2 = ∑ i, ∑ j, w i * x i * (w j * x j) := by
    rw [sq, dotProduct, Finset.sum_mul_sum]
  rw [productBundlePayoff, h, e]
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Proposition 10** (quote inconsistency is a sure profit): if `w` is a unit eigenvector of
the symmetric quote matrix `P` for a negative eigenvalue `λ`, the bundle `psdBundle w` costs
`wᵀ P w = λ < 0`, pays `(wᵀ x)² ≥ 0`, and so earns at least `|λ| > 0` whatever values `x` the
random variables take. -/
theorem psdBundle_sureProfit {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) {w : Fin n → ℝ}
    {lam : ℝ} (hw : w ⬝ᵥ w = 1) (hev : P *ᵥ w = lam • w) (hlam : lam < 0) :
    productBundleCost (psdBundle w) P = lam ∧ ∀ x : Fin n → ℝ,
      productBundlePayoff (psdBundle w) x = (w ⬝ᵥ x) ^ 2 ∧
      0 < |lam| ∧
      |lam| ≤ productBundlePayoff (psdBundle w) x - productBundleCost (psdBundle w) P := by
  have hcost : productBundleCost (psdBundle w) P = lam := by
    rw [productBundleCost_psdBundle hP, hev, dotProduct_smul, hw, smul_eq_mul, mul_one]
  refine ⟨hcost, fun x ↦ ⟨productBundlePayoff_psdBundle w x, abs_pos.mpr hlam.ne, ?_⟩⟩
  rw [productBundlePayoff_psdBundle, hcost, abs_of_neg hlam]
  nlinarith [sq_nonneg (w ⬝ᵥ x)]

/-- **Proposition 10** (the eigenvector): a symmetric quote matrix that is not positive
semidefinite has a negative least eigenvalue `λ_min`, with a unit eigenvector. -/
theorem exists_minEigenvector_of_not_posSemidef {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (hnot : ¬ P.PosSemidef) :
    ∃ (w : Fin n → ℝ) (lam : ℝ), w ⬝ᵥ w = 1 ∧ P *ᵥ w = lam • w ∧ lam < 0 ∧
      ∀ k, lam ≤ hP.eigenvalues k := by
  obtain ⟨k, hk⟩ : ∃ k, hP.eigenvalues k < 0 := by
    by_contra h
    simp only [not_exists, not_lt] at h
    exact hnot (hP.posSemidef_iff_eigenvalues_nonneg.mpr fun k ↦ h k)
  have : Nonempty (Fin n) := ⟨k⟩
  obtain ⟨k₀, hk₀⟩ := Finite.exists_min hP.eigenvalues
  refine ⟨⇑(hP.eigenvectorBasis k₀), hP.eigenvalues k₀, ?_, hP.mulVec_eigenvectorBasis k₀,
    (hk₀ k).trans_lt hk, hk₀⟩
  have h1 : ‖hP.eigenvectorBasis k₀‖ = 1 := hP.eigenvectorBasis.orthonormal.1 k₀
  have h2 : ⟪hP.eigenvectorBasis k₀, hP.eigenvectorBasis k₀⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, h1, one_pow]
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
  simpa using h2

/-- **Proposition 10** (quote inconsistency is a sure profit), as stated: the quotes admit a
joint distribution iff `P ⪰ 0`; otherwise, for a unit eigenvector `w` of the least eigenvalue
`λ_min < 0`, the bundle buying `w i ^ 2` units of security `i i` and `2 w i w j` units of
security `i j`, `i < j`, costs `λ_min`, pays `(wᵀ x)² ≥ 0`, and earns at least `|λ_min|` in every
outcome. -/
theorem quoteInconsistency_sureProfit {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) :
    (SecondMomentQuotesRealizable P ↔ P.PosSemidef) ∧
    (¬ P.PosSemidef → ∃ (w : Fin n → ℝ) (lam : ℝ), w ⬝ᵥ w = 1 ∧ P *ᵥ w = lam • w ∧ lam < 0 ∧
      (∀ k, lam ≤ hP.eigenvalues k) ∧ productBundleCost (psdBundle w) P = lam ∧
      ∀ x : Fin n → ℝ, 0 ≤ productBundlePayoff (psdBundle w) x ∧
        |lam| ≤ productBundlePayoff (psdBundle w) x - productBundleCost (psdBundle w) P) := by
  refine ⟨secondMomentQuotesRealizable_iff_posSemidef, fun hnot ↦ ?_⟩
  obtain ⟨w, lam, hw, hev, hlam, hmin⟩ := exists_minEigenvector_of_not_posSemidef hP hnot
  obtain ⟨hcost, hx⟩ := psdBundle_sureProfit hP.isSymm hw hev hlam
  refine ⟨w, lam, hw, hev, hlam, hmin, hcost, fun x ↦ ⟨?_, (hx x).2.2⟩⟩
  rw [(hx x).1]
  exact sq_nonneg _

/-- **Proposition 10** (the triangle): on three coordinates the quoted pairs `{i, j}`, `i < j`,
are exactly the edges of the cycle graph on three vertices, a triangle, and there are three of
them. -/
theorem quotedPairs_three_eq_edgeSet_cycleGraph :
    (fun p : Fin 3 × Fin 3 ↦ s(p.1, p.2)) '' {p | p.1 < p.2} =
        (SimpleGraph.cycleGraph 3).edgeSet ∧
      (SimpleGraph.cycleGraph 3).edgeFinset.card = 3 := by
  refine ⟨?_, by decide⟩
  rw [SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.edgeSet_top]
  ext e
  induction e using Sym2.ind with
  | mk a b =>
    simp only [mem_image, mem_ofPred_eq, mem_compl_iff, Sym2.mem_diagSet, Sym2.mk_isDiag_iff]
    revert a b
    decide

end Proposition10

/-! ### Proposition 11: arbitrage is separation -/

section Proposition11

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The infimum `inf_{z ∈ K} ⟪y, z⟫` of the value of the portfolio `y` over the set `K`
(Proposition 11), in `EReal`: `⊤` for an empty `K`, `⊥` when unbounded below. -/
def infPairingOn (K : Set E) (y : E) : EReal :=
  ⨅ z ∈ K, ((⟪y, z⟫ : ℝ) : EReal)

/-- The portfolio `y` is a separating functional for the quotes `x` against the set `K`:
`⟪y, x⟫ < inf_{z ∈ K} ⟪y, z⟫` (Proposition 11). -/
def IsSeparatingPortfolio (K : Set E) (x y : E) : Prop :=
  ((⟪y, x⟫ : ℝ) : EReal) < infPairingOn K y

/-- **Proposition 11** (the payoff-hull hypothesis): if `z ∈ K`, then
`inf_{z' ∈ K} ⟪y, z'⟫ ≤ ⟪y, z⟫`; in particular `inf_K ⟪y, ·⟫ ≤ ⟪y, φ ω⟫` when every attainable
payoff `φ ω` lies in `K`. -/
theorem infPairingOn_le {K : Set E} {z : E} (hz : z ∈ K) (y : E) :
    infPairingOn K y ≤ ((⟪y, z⟫ : ℝ) : EReal) :=
  biInf_le (fun z ↦ ((⟪y, z⟫ : ℝ) : EReal)) hz

/-- **Proposition 11** (a separating functional is a sure profit): if every attainable payoff
`φ ω` lies in `K`, a portfolio `y` separating the quotes `x` from `K` costs `⟪y, x⟫`, strictly
less than its payoff `⟪y, φ ω⟫` in every outcome. -/
theorem IsSeparatingPortfolio.sureProfit {K : Set E} {φ : Ω → E} (hK : ∀ ω, φ ω ∈ K)
    {x y : E} (hy : IsSeparatingPortfolio K x y) (ω : Ω) : ⟪y, x⟫ < ⟪y, φ ω⟫ :=
  EReal.coe_lt_coe_iff.mp (hy.trans_le (infPairingOn_le (hK ω) y))

/-- **Proposition 11** (the separating-hyperplane theorem read as a trade): quotes `x` outside a
closed convex set `K` of a real Hilbert space admit a separating portfolio. -/
theorem exists_separatingPortfolio [CompleteSpace E] {K : Set E} (hconv : Convex ℝ K)
    (hclosed : IsClosed K) {x : E} (hx : x ∉ K) : ∃ y, IsSeparatingPortfolio K x y := by
  obtain ⟨f, u, hfx, hfK⟩ := geometric_hahn_banach_point_closed hconv hclosed hx
  refine ⟨(InnerProductSpace.toDual ℝ E).symm f, ?_⟩
  rw [IsSeparatingPortfolio, InnerProductSpace.toDual_symm_apply]
  refine (EReal.coe_lt_coe_iff.mpr hfx).trans_le (le_iInf₂ fun z hz ↦ ?_)
  rw [InnerProductSpace.toDual_symm_apply]
  exact EReal.coe_le_coe_iff.mpr (hfK z hz).le

/-- **Proposition 11** (arbitrage is separation): let `K` be the closed convex hull of the
attainable payoff vectors `φ ω` in a finite-dimensional real inner product space. If the quotes
`x` are not in `K`, a separating functional exists, and any separating functional `y` is a
portfolio whose price `⟪y, x⟫` is strictly less than its payoff `⟪y, φ ω⟫` in every outcome. -/
theorem separatingPortfolio_sureProfit [FiniteDimensional ℝ E] (φ : Ω → E) {x : E}
    (hx : x ∉ closedConvexHull ℝ (range φ)) :
    (∃ y, IsSeparatingPortfolio (closedConvexHull ℝ (range φ)) x y) ∧
      ∀ y, IsSeparatingPortfolio (closedConvexHull ℝ (range φ)) x y →
        ∀ ω, ⟪y, x⟫ < ⟪y, φ ω⟫ :=
  ⟨exists_separatingPortfolio convex_closedConvexHull isClosed_closedConvexHull hx,
    fun _ hy ↦ hy.sureProfit fun ω ↦ subset_closedConvexHull (mem_range_self ω)⟩

/-- **Proposition 11** (image under a linear security map): when the securities pay `A (φ ω)`
for a linear map `A`, and `K` is the image under `A` of the closed convex hull of the payoffs,
any separating functional for quotes `x ∉ K` is a sure profit; one exists whenever this image is
closed. -/
theorem separatingPortfolio_sureProfit_image {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : E →ₗ[ℝ] F) (φ : Ω → E) {x : F}
    (hx : x ∉ A '' closedConvexHull ℝ (range φ)) :
    (IsClosed (A '' closedConvexHull ℝ (range φ)) →
        ∃ y, IsSeparatingPortfolio (A '' closedConvexHull ℝ (range φ)) x y) ∧
      ∀ y, IsSeparatingPortfolio (A '' closedConvexHull ℝ (range φ)) x y →
        ∀ ω, ⟪y, x⟫ < ⟪y, A (φ ω)⟫ :=
  ⟨fun hclosed ↦ exists_separatingPortfolio (convex_closedConvexHull.linear_image A) hclosed hx,
    fun _ hy ↦ hy.sureProfit fun ω ↦
      mem_image_of_mem A (subset_closedConvexHull (mem_range_self ω))⟩

/-- **Proposition 11** (image under a linear security map, finitely many outcomes): with finitely
many outcomes the image of the closed convex hull is compact, hence closed, so quotes outside it
admit a separating portfolio, and every separating portfolio is a sure profit. -/
theorem separatingPortfolio_sureProfit_image_of_finite [Finite Ω] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) (φ : Ω → E) {x : F} (hx : x ∉ A '' closedConvexHull ℝ (range φ)) :
    (∃ y, IsSeparatingPortfolio (A '' closedConvexHull ℝ (range φ)) x y) ∧
      ∀ y, IsSeparatingPortfolio (A '' closedConvexHull ℝ (range φ)) x y →
        ∀ ω, ⟪y, x⟫ < ⟪y, A (φ ω)⟫ := by
  have hcompact : IsCompact (convexHull ℝ (range φ)) :=
    (finite_range φ).isCompact_convexHull ℝ
  have hclosed : IsClosed (A '' closedConvexHull ℝ (range φ)) := by
    rw [closedConvexHull_eq_closure_convexHull, hcompact.isClosed.closure_eq]
    exact (hcompact.image (LinearMap.continuous_of_finiteDimensional A)).isClosed
  exact ⟨(separatingPortfolio_sureProfit_image A φ hx).1 hclosed,
    (separatingPortfolio_sureProfit_image A φ hx).2⟩

/-- The hyperbola payoffs `(t, 1 / t)`, `t > 0`, of the image counterexample of Proposition 11. -/
def hyperbolaPayoff (t : {t : ℝ // 0 < t}) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(t : ℝ), 1 / t]

/-- The closed convex set `{z | 0 ≤ z 0, 0 ≤ z 1, 1 ≤ z 0 * z 1}` above the hyperbola. -/
private theorem closedConvexHull_hyperbolaPayoff_subset :
    closedConvexHull ℝ (range hyperbolaPayoff) ⊆
      {z | 0 ≤ z 0} ∩ {z | 0 ≤ z 1} ∩ {z | 1 ≤ z 0 * z 1} := by
  refine closedConvexHull_min ?_ ?_ ?_
  · rintro _ ⟨⟨t, ht⟩, rfl⟩
    simp only [hyperbolaPayoff, mem_inter_iff, mem_ofPred_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨⟨ht.le, by positivity⟩, ?_⟩
    rw [mul_one_div_cancel ht.ne']
  · rintro z ⟨⟨hz0, hz1⟩, hz⟩ w ⟨⟨hw0, hw1⟩, hw⟩ a b ha hb hab
    simp only [mem_inter_iff, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hz0 hz1 hz hw0 hw1 hw ⊢
    have huv : 1 ≤ z 0 * w 1 * (w 0 * z 1) := by
      have := one_le_mul_of_one_le_of_one_le hz hw
      linarith [show z 0 * w 1 * (w 0 * z 1) = z 0 * z 1 * (w 0 * w 1) by ring]
    have hsum : 2 ≤ z 0 * w 1 + w 0 * z 1 := by
      nlinarith [sq_nonneg (z 0 * w 1 - w 0 * z 1), mul_nonneg hz0 hw1, mul_nonneg hw0 hz1]
    have t1 : a ^ 2 ≤ a ^ 2 * (z 0 * z 1) := le_mul_of_one_le_right (sq_nonneg a) hz
    have t2 : a * b * 2 ≤ a * b * (z 0 * w 1 + w 0 * z 1) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg ha hb)
    have t3 : b ^ 2 ≤ b ^ 2 * (w 0 * w 1) := le_mul_of_one_le_right (sq_nonneg b) hw
    have hab2 : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
    refine ⟨⟨by positivity, by positivity⟩, ?_⟩
    nlinarith
  · exact ((isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop))).inter
      (isClosed_le continuous_const (by fun_prop))

/-- **Proposition 11** (image variant, a counterexample to existence without closedness): the
image of the closed convex hull of the hyperbola payoffs `(t, 1 / t)` under the first-coordinate
security map omits the quote `0` and is not closed, and no portfolio separates `0` from it,
although the portfolio `1` is a sure profit (it costs `0` and pays `t > 0`). So the image variant
of Proposition 11 needs the image to be closed for a separating functional to exist, as in
`separatingPortfolio_sureProfit_image`. -/
theorem separatingPortfolio_image_counterexample :
    (0 : ℝ) ∉ EuclideanSpace.projₗ 0 '' closedConvexHull ℝ (range hyperbolaPayoff) ∧
      ¬ IsClosed (EuclideanSpace.projₗ 0 '' closedConvexHull ℝ (range hyperbolaPayoff)) ∧
      (¬ ∃ y : ℝ, IsSeparatingPortfolio
        (EuclideanSpace.projₗ 0 '' closedConvexHull ℝ (range hyperbolaPayoff)) 0 y) ∧
      ∀ t, ⟪(1 : ℝ), 0⟫ < ⟪(1 : ℝ), EuclideanSpace.projₗ 0 (hyperbolaPayoff t)⟫ := by
  have hpay : ∀ t : {t : ℝ // 0 < t},
      EuclideanSpace.projₗ (0 : Fin 2) (hyperbolaPayoff t) = (t : ℝ) := fun _ ↦ rfl
  have hout : (0 : ℝ) ∉ EuclideanSpace.projₗ 0 '' closedConvexHull ℝ (range hyperbolaPayoff) := by
    rintro ⟨z, hz, hz0⟩
    obtain ⟨⟨-, -⟩, h1⟩ := closedConvexHull_hyperbolaPayoff_subset hz
    have hz0' : z 0 = 0 := hz0
    rw [mem_ofPred_eq, hz0', zero_mul] at h1
    exact absurd h1 (by norm_num)
  have hnosep : ¬ ∃ y : ℝ, IsSeparatingPortfolio
      (EuclideanSpace.projₗ 0 '' closedConvexHull ℝ (range hyperbolaPayoff)) 0 y := by
    rintro ⟨y, hy⟩
    rw [IsSeparatingPortfolio, inner_zero_right, EReal.coe_zero] at hy
    obtain ⟨r, hr0, hrK⟩ := EReal.lt_iff_exists_real_btwn.mp hy
    have hr : 0 < r := EReal.coe_pos.mp hr0
    have hd : 0 < |y| + 1 := by positivity
    have ht : 0 < r / (|y| + 1) := div_pos hr hd
    have hmem : EuclideanSpace.projₗ (0 : Fin 2) (hyperbolaPayoff ⟨r / (|y| + 1), ht⟩) ∈
        EuclideanSpace.projₗ 0 '' closedConvexHull ℝ (range hyperbolaPayoff) :=
      mem_image_of_mem _ (subset_closedConvexHull (mem_range_self _))
    have hlt := EReal.coe_lt_coe_iff.mp (hrK.trans_le (infPairingOn_le hmem y))
    rw [hpay, Real.inner_apply] at hlt
    have hcancel : r / (|y| + 1) * (|y| + 1) = r := div_mul_cancel₀ r hd.ne'
    have hle : y * (r / (|y| + 1)) ≤ |y| * (r / (|y| + 1)) :=
      mul_le_mul_of_nonneg_right (le_abs_self y) ht.le
    nlinarith
  refine ⟨hout, fun hc ↦ hnosep ((separatingPortfolio_sureProfit_image _ _ hout).1 hc), hnosep,
    fun t ↦ ?_⟩
  rw [hpay, Real.inner_apply, Real.inner_apply, mul_zero, one_mul]
  exact t.property

/-- First-order expansion of the maker's charge along the ray `δ ↦ q + δ • y`: if `C` has
gradient `x` at `q`, then for every `ε > 0`, `|C (q + δ • y) - C q - δ ⟪y, x⟫| ≤ ε δ` for all
sufficiently small `δ > 0`. -/
private theorem exists_abs_charge_sub_le [CompleteSpace E] {C : E → ℝ} {q x : E}
    (hC : HasGradientAt C x q) (y : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → |C (q + δ • y) - C q - δ * ⟪y, x⟫| ≤ ε * δ := by
  have hline : HasDerivAt (fun t : ℝ ↦ C (q + t • y)) ⟪x, y⟫ 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ q + t • y) y 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add q
    have h2 : HasFDerivAt C (InnerProductSpace.toDual ℝ E x) (q + (0 : ℝ) • y) := by
      simpa using hC.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    rw [InnerProductSpace.toDual_apply_apply] at h3
    exact h3
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO_nhds_zero.mp hline).def hε)
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ ↦ ?_⟩
  have hδ' := hball (y := δ) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hδ])
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hδ] at hδ'
  rwa [real_inner_comm] at hδ'

/-- **Proposition 11** (the local statement for nonlinear makers, the rate): let the maker's cost
`C` have gradient `x` at the state `q` and let every attainable payoff `φ ω` lie in `K`. If the
separating margin `inf_{z ∈ K} ⟪y, z⟫ - ⟪y, x⟫` of the portfolio `y` exceeds `f ‖y‖ + m`, then for
all sufficiently small `δ > 0` the trade `δ y`, net of the fee `f δ ‖y‖`, earns at least `m δ` in
every outcome: the profit comes at a rate in `δ`, not in the size of `y`. -/
theorem localSeparation_sureProfit_rate [CompleteSpace E] {φ : Ω → E} {K : Set E}
    (hK : ∀ ω, φ ω ∈ K) {C : E → ℝ} {q x y : E} (hC : HasGradientAt C x q) {f m : ℝ}
    (hmargin : ((⟪y, x⟫ + f * ‖y‖ + m : ℝ) : EReal) < infPairingOn K y) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ ω,
      m * δ ≤ δ * ⟪y, φ ω⟫ - (C (q + δ • y) - C q) - f * δ * ‖y‖ := by
  obtain ⟨c, hc, hcK⟩ := EReal.lt_iff_exists_real_btwn.mp hmargin
  have hcφ : ∀ ω, c ≤ ⟪y, φ ω⟫ := fun ω ↦
    EReal.coe_le_coe_iff.mp (hcK.le.trans (infPairingOn_le (hK ω) y))
  have hε : 0 < c - (⟪y, x⟫ + f * ‖y‖ + m) := by
    linarith [EReal.coe_lt_coe_iff.mp hc]
  obtain ⟨δ₀, hδ₀, hexp⟩ := exists_abs_charge_sub_le hC y hε
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ ω ↦ ?_⟩
  have habs := (abs_le.mp (hexp δ hδ hδδ₀)).2
  have h1 : δ * c ≤ δ * ⟪y, φ ω⟫ := mul_le_mul_of_nonneg_left (hcφ ω) hδ.le
  nlinarith

/-- **Proposition 11** (the local statement for nonlinear makers): let the maker's cost `C` have
gradient `x` at the state `q`, let every attainable payoff `φ ω` lie in `K`, and let the
separating margin `inf_{z ∈ K} ⟪y, z⟫ - ⟪y, x⟫` of the portfolio `y` exceed `f ‖y‖`. Then for all
sufficiently small `δ > 0` the trade `δ y`, net of the fee `f δ ‖y‖`, is a sure profit. The sign
of `f` is not used. -/
theorem localSeparation_sureProfit [CompleteSpace E] {φ : Ω → E} {K : Set E}
    (hK : ∀ ω, φ ω ∈ K) {C : E → ℝ} {q x y : E} (hC : HasGradientAt C x q) {f : ℝ}
    (hmargin : ((⟪y, x⟫ + f * ‖y‖ : ℝ) : EReal) < infPairingOn K y) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ ω,
      0 < δ * ⟪y, φ ω⟫ - (C (q + δ • y) - C q) - f * δ * ‖y‖ := by
  obtain ⟨c, hc, hcK⟩ := EReal.lt_iff_exists_real_btwn.mp hmargin
  have hc' := EReal.coe_lt_coe_iff.mp hc
  set m := (c - (⟪y, x⟫ + f * ‖y‖)) / 2 with hm
  have hmpos : 0 < m := by linarith
  have hmargin' : ((⟪y, x⟫ + f * ‖y‖ + m : ℝ) : EReal) < infPairingOn K y :=
    (EReal.coe_lt_coe_iff.mpr (by linarith)).trans hcK
  obtain ⟨δ₀, hδ₀, h⟩ := localSeparation_sureProfit_rate hK hC hmargin'
  exact ⟨δ₀, hδ₀, fun δ hδ hδδ₀ ω ↦ (mul_pos hmpos hδ).trans_le (h δ hδ hδδ₀ ω)⟩

/-- A small trade `δ y` loses money, net of the fee `f δ ‖y‖`, in any outcome `ω₀` whose payoff
margin `⟪y, φ ω₀⟫ - ⟪y, x⟫` over the marginal price `⟪y, x⟫` is below the fee `f ‖y‖`. -/
theorem localTrade_loss_of_margin_lt_fee [CompleteSpace E] {φ : Ω → E} {C : E → ℝ} {q x y : E}
    (hC : HasGradientAt C x q) {f : ℝ} {ω₀ : Ω} (hω₀ : ⟪y, φ ω₀⟫ - ⟪y, x⟫ < f * ‖y‖) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      δ * ⟪y, φ ω₀⟫ - (C (q + δ • y) - C q) - f * δ * ‖y‖ < 0 := by
  have hε : 0 < (f * ‖y‖ - (⟪y, φ ω₀⟫ - ⟪y, x⟫)) / 2 := by linarith
  obtain ⟨δ₀, hδ₀, hexp⟩ := exists_abs_charge_sub_le hC y hε
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ ↦ ?_⟩
  have habs := (abs_le.mp (hexp δ hδ hδδ₀)).1
  have h2 : 0 < δ * ((f * ‖y‖ - (⟪y, φ ω₀⟫ - ⟪y, x⟫)) / 2) := mul_pos hδ hε
  nlinarith

/-- **Proposition 11** (the local statement for nonlinear makers, the converse: "a margin below
that is suppressed by Proposition 3"). Let the maker's cost `C` have gradient `x` at the state
`q`, and let the worst payoff of the portfolio `y` be attained at the outcome `ω₀`, in the sense
that `inf_{z ∈ K} ⟪y, z⟫ = ⟪y, φ ω₀⟫`; when every payoff lies in `K` this is
`min_ω ⟪y, φ ω⟫ = inf_{z ∈ K} ⟪y, z⟫`. If the separating margin `inf_{z ∈ K} ⟪y, z⟫ - ⟪y, x⟫`
is below `f ‖y‖`, then for all sufficiently small `δ > 0` the trade `δ y`, net of the fee
`f δ ‖y‖`, is not a sure profit: it loses money in the outcome `ω₀`. -/
theorem localSeparation_not_sureProfit [CompleteSpace E] {φ : Ω → E} {K : Set E} {C : E → ℝ}
    {q x y : E} (hC : HasGradientAt C x q) {f : ℝ} {ω₀ : Ω}
    (hmin : infPairingOn K y = ((⟪y, φ ω₀⟫ : ℝ) : EReal))
    (hmargin : infPairingOn K y < ((⟪y, x⟫ + f * ‖y‖ : ℝ) : EReal)) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      (¬ ∀ ω, 0 < δ * ⟪y, φ ω⟫ - (C (q + δ • y) - C q) - f * δ * ‖y‖) ∧
        δ * ⟪y, φ ω₀⟫ - (C (q + δ • y) - C q) - f * δ * ‖y‖ < 0 := by
  rw [hmin, EReal.coe_lt_coe_iff] at hmargin
  obtain ⟨δ₀, hδ₀, h⟩ := localTrade_loss_of_margin_lt_fee (φ := φ) (y := y) (f := f)
    (ω₀ := ω₀) hC (by linarith)
  exact ⟨δ₀, hδ₀, fun δ hδ hδδ₀ ↦
    ⟨fun hall ↦ lt_asymm (hall ω₀) (h δ hδ hδδ₀), h δ hδ hδδ₀⟩⟩

/-- When the outcome `ω₀` attains the worst payoff `min_ω ⟪y, φ ω⟫` of the portfolio `y`, the
infimum of `⟪y, ·⟫` over the closed convex hull of the payoffs is that worst payoff. -/
theorem infPairingOn_closedConvexHull_eq {φ : Ω → E} {y : E} {ω₀ : Ω}
    (hω₀ : ∀ ω, ⟪y, φ ω₀⟫ ≤ ⟪y, φ ω⟫) :
    infPairingOn (closedConvexHull ℝ (range φ)) y = ((⟪y, φ ω₀⟫ : ℝ) : EReal) := by
  have hsub : closedConvexHull ℝ (range φ) ⊆ {z | ⟪y, φ ω₀⟫ ≤ ⟪y, z⟫} := by
    refine closedConvexHull_min ?_ ?_ (isClosed_le continuous_const (by fun_prop))
    · rintro _ ⟨ω, rfl⟩
      exact hω₀ ω
    · intro z₁ h₁ z₂ h₂ a b ha hb hab
      simp only [mem_ofPred_eq, inner_add_right, real_inner_smul_right] at h₁ h₂ ⊢
      obtain rfl : b = 1 - a := by linarith
      nlinarith [mul_nonneg ha (sub_nonneg.mpr h₁), mul_nonneg hb (sub_nonneg.mpr h₂)]
  exact le_antisymm (infPairingOn_le (subset_closedConvexHull (mem_range_self ω₀)) y)
    (le_iInf₂ fun z hz ↦ EReal.coe_le_coe_iff.mpr (hsub hz))

/-- **Proposition 11** (the local converse, with `K` the closed convex hull of the payoffs): if
the outcome `ω₀` attains the worst payoff `min_ω ⟪y, φ ω⟫` and the separating margin is below
`f ‖y‖`, then for all sufficiently small `δ > 0` the trade `δ y` is not a sure profit. -/
theorem localSeparation_not_sureProfit_of_worst [CompleteSpace E] {φ : Ω → E} {C : E → ℝ}
    {q x y : E} (hC : HasGradientAt C x q) {f : ℝ} {ω₀ : Ω} (hω₀ : ∀ ω, ⟪y, φ ω₀⟫ ≤ ⟪y, φ ω⟫)
    (hmargin :
      infPairingOn (closedConvexHull ℝ (range φ)) y < ((⟪y, x⟫ + f * ‖y‖ : ℝ) : EReal)) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      (¬ ∀ ω, 0 < δ * ⟪y, φ ω⟫ - (C (q + δ • y) - C q) - f * δ * ‖y‖) ∧
        δ * ⟪y, φ ω₀⟫ - (C (q + δ • y) - C q) - f * δ * ‖y‖ < 0 :=
  localSeparation_not_sureProfit hC (infPairingOn_closedConvexHull_eq hω₀) hmargin

/-! #### Proposition 10 as the instance `K = {P ⪰ 0}` of Proposition 11 -/

variable {n : ℕ}

/-- The attainable payoff vector of Proposition 10 in the outcome `x`: the matrix `x xᵀ` of the
products `x i * x j`, as a vector of `EuclideanSpace ℝ (Fin n × Fin n)`, whose inner product is
the trace (Frobenius) pairing of matrices. -/
def secondMomentPayoff (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin n × Fin n) :=
  WithLp.toLp 2 fun p ↦ x p.1 * x p.2

/-- A matrix as a vector of `EuclideanSpace ℝ (Fin n × Fin n)` (Frobenius pairing). -/
def frobeniusVec (P : Matrix (Fin n) (Fin n) ℝ) : EuclideanSpace ℝ (Fin n × Fin n) :=
  WithLp.toLp 2 fun p ↦ P p.1 p.2

/-- A vector of `EuclideanSpace ℝ (Fin n × Fin n)` read as a matrix. -/
def frobeniusMatrix (Z : EuclideanSpace ℝ (Fin n × Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Z (i, j)

/-- The entries of `secondMomentPayoff x` are the products `x i * x j`. -/
@[simp]
theorem secondMomentPayoff_apply (x : Fin n → ℝ) (p : Fin n × Fin n) :
    secondMomentPayoff x p = x p.1 * x p.2 :=
  rfl

/-- The entries of `frobeniusMatrix Z`. -/
@[simp]
theorem frobeniusMatrix_apply (Z : EuclideanSpace ℝ (Fin n × Fin n)) (i j : Fin n) :
    frobeniusMatrix Z i j = Z (i, j) :=
  rfl

/-- `frobeniusMatrix` undoes `frobeniusVec`. -/
@[simp]
theorem frobeniusMatrix_frobeniusVec (P : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusMatrix (frobeniusVec P) = P :=
  rfl

/-- Read as a matrix, the attainable payoff `secondMomentPayoff x` is `x xᵀ`. -/
theorem frobeniusMatrix_secondMomentPayoff (x : Fin n → ℝ) :
    frobeniusMatrix (secondMomentPayoff x) = Matrix.vecMulVec x x :=
  rfl

/-- The inner product of `EuclideanSpace ℝ (Fin n × Fin n)` is the Frobenius pairing
`⟨Y, Z⟩ = ∑ i j, Y i j * Z i j` of matrices. -/
theorem frobenius_inner_eq_sum (Y Z : EuclideanSpace ℝ (Fin n × Fin n)) :
    ⟪Y, Z⟫ = ∑ i, ∑ j, Y (i, j) * Z (i, j) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

/-- `secondMomentPayoff w` pairs with a vector `Z` as the quadratic form `wᵀ Z w`. -/
theorem inner_secondMomentPayoff (w : Fin n → ℝ) (Z : EuclideanSpace ℝ (Fin n × Fin n)) :
    ⟪secondMomentPayoff w, Z⟫ = w ⬝ᵥ (frobeniusMatrix Z *ᵥ w) := by
  rw [frobenius_inner_eq_sum]
  simp only [dotProduct, Matrix.mulVec, frobeniusMatrix_apply, secondMomentPayoff_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The positive semidefinite cone, as a set of vectors of `EuclideanSpace ℝ (Fin n × Fin n)`,
is closed. -/
private theorem isClosed_setOf_posSemidef_frobeniusMatrix :
    IsClosed {Z : EuclideanSpace ℝ (Fin n × Fin n) | (frobeniusMatrix Z).PosSemidef} := by
  have hset : {Z : EuclideanSpace ℝ (Fin n × Fin n) | (frobeniusMatrix Z).PosSemidef} =
      (⋂ i, ⋂ j, {Z | Z (j, i) = Z (i, j)}) ∩
        ⋂ v : Fin n → ℝ, {Z | 0 ≤ ∑ i, v i * ∑ j, Z (i, j) * v j} := by
    ext Z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Matrix.posSemidef_iff_dotProduct_mulVec,
      Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff, frobeniusMatrix, Matrix.of_apply,
      dotProduct, Matrix.mulVec, star_trivial]
  rw [hset]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq (by fun_prop) (by fun_prop)) (isClosed_iInter fun v ↦
      isClosed_le continuous_const (by fun_prop))

/-- **Proposition 11** (Proposition 10 is the instance `K = {P ⪰ 0}`): the closed convex hull of
the attainable second-moment payoffs `x xᵀ` is the cone of positive semidefinite matrices. -/
theorem closedConvexHull_range_secondMomentPayoff :
    closedConvexHull ℝ (range (secondMomentPayoff (n := n))) =
      {Z | (frobeniusMatrix Z).PosSemidef} := by
  apply subset_antisymm
  · refine closedConvexHull_min ?_ ?_ isClosed_setOf_posSemidef_frobeniusMatrix
    · rintro _ ⟨x, rfl⟩
      rw [mem_ofPred_eq, frobeniusMatrix_secondMomentPayoff]
      simpa using Matrix.posSemidef_vecMulVec_self_star x
    · intro Z₁ h₁ Z₂ h₂ a b ha hb _
      have :
          frobeniusMatrix (a • Z₁ + b • Z₂) = a • frobeniusMatrix Z₁ + b • frobeniusMatrix Z₂ := by
        ext i j
        simp [frobeniusMatrix]
      rw [mem_ofPred_eq, this]
      exact (h₁.smul ha).add (h₂.smul hb)
  · intro Z hZ
    by_contra hnot
    obtain ⟨y, hy⟩ :=
      exists_separatingPortfolio convex_closedConvexHull isClosed_closedConvexHull hnot
    obtain ⟨u, hu, huK⟩ := EReal.lt_iff_exists_real_btwn.mp hy
    have hφ : ∀ x, u ≤ ⟪y, secondMomentPayoff x⟫ := fun x ↦ EReal.coe_le_coe_iff.mp
      (huK.le.trans (infPairingOn_le (subset_closedConvexHull (mem_range_self x)) y))
    obtain ⟨μ, hprob, hμ⟩ := secondMomentQuotesRealizable_of_posSemidef hZ
    have hint : ∀ i j, Integrable (fun x : Fin n → ℝ ↦ y (i, j) * (x i * x j)) μ :=
      fun i j ↦ (hμ i j).1.const_mul _
    have hpay : ∀ x, ⟪y, secondMomentPayoff x⟫ = ∑ i, ∑ j, y (i, j) * (x i * x j) := by
      intro x
      rw [frobenius_inner_eq_sum]
      rfl
    have hgint : Integrable (fun x ↦ ⟪y, secondMomentPayoff x⟫) μ := by
      simp_rw [hpay]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j
    have hE : ∫ x, ⟪y, secondMomentPayoff x⟫ ∂μ = ⟪y, Z⟫ := by
      simp_rw [hpay, frobenius_inner_eq_sum y Z]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, (hμ i j).2, frobeniusMatrix_apply]
    have hle : u ≤ ⟪y, Z⟫ := by
      rw [← hE]
      calc u = ∫ _x, u ∂μ := by simp
        _ ≤ ∫ x, ⟪y, secondMomentPayoff x⟫ ∂μ := integral_mono (integrable_const u) hgint hφ
    exact absurd (EReal.coe_lt_coe_iff.mp hu) (not_lt.mpr hle)

/-- **Proposition 11** (Proposition 10 is the instance `K = {P ⪰ 0}`): quotes `P` lie in the
closed convex hull of the attainable payoffs `x xᵀ` iff `P ⪰ 0`. -/
theorem frobeniusVec_mem_closedConvexHull_iff {P : Matrix (Fin n) (Fin n) ℝ} :
    frobeniusVec P ∈ closedConvexHull ℝ (range (secondMomentPayoff (n := n))) ↔ P.PosSemidef := by
  rw [closedConvexHull_range_secondMomentPayoff, mem_ofPred_eq, frobeniusMatrix_frobeniusVec]

/-- **Proposition 11** (Proposition 10 is the instance `K = {P ⪰ 0}`): for symmetric quotes `P`
with a unit eigenvector `w` of a negative eigenvalue `λ`, the vector `w wᵀ` is a separating
functional for `P` against the closed convex hull of the attainable payoffs `x xᵀ`. Its price
`⟪w wᵀ, P⟫` and its payoff `⟪w wᵀ, x xᵀ⟫` are the cost `λ` and the payoff `(wᵀ x)²` of the
bundle `psdBundle w` of Proposition 10. -/
theorem psdBundle_isSeparatingPortfolio {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {w : Fin n → ℝ} {lam : ℝ} (hw : w ⬝ᵥ w = 1) (hev : P *ᵥ w = lam • w) (hlam : lam < 0) :
    IsSeparatingPortfolio (closedConvexHull ℝ (range (secondMomentPayoff (n := n))))
        (frobeniusVec P) (secondMomentPayoff w) ∧
      ⟪secondMomentPayoff w, frobeniusVec P⟫ = productBundleCost (psdBundle w) P ∧
      ∀ x, ⟪secondMomentPayoff w, secondMomentPayoff x⟫ = productBundlePayoff (psdBundle w) x := by
  have hcost : ⟪secondMomentPayoff w, frobeniusVec P⟫ = productBundleCost (psdBundle w) P := by
    rw [inner_secondMomentPayoff, productBundleCost_psdBundle hP, frobeniusMatrix_frobeniusVec]
  refine ⟨?_, hcost, fun x ↦ ?_⟩
  · rw [IsSeparatingPortfolio, hcost, (psdBundle_sureProfit hP hw hev hlam).1,
      closedConvexHull_range_secondMomentPayoff]
    refine (EReal.coe_lt_coe_iff.mpr hlam).trans_le (le_iInf₂ fun Z hZ ↦ ?_)
    rw [inner_secondMomentPayoff]
    have hZ' : (frobeniusMatrix Z).PosSemidef := hZ
    have := hZ'.dotProduct_mulVec_nonneg w
    rw [star_trivial] at this
    exact EReal.coe_le_coe_iff.mpr this
  · have hZ : (Matrix.vecMulVec x x).IsSymm :=
      Matrix.IsSymm.ext fun i j ↦ by simp only [Matrix.vecMulVec_apply, mul_comm]
    rw [inner_secondMomentPayoff, frobeniusMatrix_secondMomentPayoff, productBundlePayoff,
      ← sum_psdBundle_mul_of_isSymm hZ w]
    rfl

end Proposition11

/-! ### The Principle of accessible arbitrage -/

section AccessibleArbitrage

variable {X P Ω : Type*}

/-- **Principle** (accessible arbitrage, the market): venue states `x : X`, which encode the
executable books and depth, portfolios `π : P` and outcomes `ω : Ω`, with the payoff
`payoff ω π` of a portfolio, its execution cost `executionCost x π` against the books, and the
fees `fees f π` at the fee level `f`. Fees vanish at fee level zero and increase with the fee
level, so they are nonnegative (`ArbitrageMarket.fees_nonneg`). -/
structure ArbitrageMarket (X P Ω : Type*) where
  /-- The payoff `payoff_ω(π)` of the portfolio `π` in the outcome `ω`. -/
  payoff : Ω → P → ℝ
  /-- The cost `executionCost_x(π)` of executing the portfolio `π` in the venue state `x`. -/
  executionCost : X → P → ℝ
  /-- The fees `fees_f(π)` charged on the portfolio `π` at the fee level `f`. -/
  fees : ℝ≥0 → P → ℝ
  /-- No fees at fee level zero. -/
  fees_zero : ∀ π, fees 0 π = 0
  /-- Fees increase with the fee level. -/
  fees_mono : ∀ π, Monotone fun f ↦ fees f π

namespace ArbitrageMarket

variable (M : ArbitrageMarket X P Ω)

/-- Fees are nonnegative. -/
theorem fees_nonneg (f : ℝ≥0) (π : P) : 0 ≤ M.fees f π :=
  (M.fees_zero π).ge.trans (M.fees_mono π (zero_le : (0 : ℝ≥0) ≤ f))

/-- **Principle** (the guaranteed profit): `V_f(π; x) = inf_ω [payoff_ω(π) - executionCost_x(π) -
fees_f(π)]`, as an extended real: `⊤` when there are no outcomes, `⊥` when the profit is
unbounded below. -/
def guaranteedProfit (f : ℝ≥0) (π : P) (x : X) : EReal :=
  ⨅ ω, ((M.payoff ω π - M.executionCost x π - M.fees f π : ℝ) : EReal)

/-- **Principle** (exact coherence, Proposition 1): the venue states `K` that admit no sure
profit in the convention of Section 2, that is, no portfolio `π` whose frictionless profit
`payoff_ω(π) - executionCost_x(π)` is strictly positive in every outcome `ω`. -/
def coherentSet : Set X :=
  {x | ¬ ∃ π, ∀ ω, 0 < M.payoff ω π - M.executionCost x π}

/-- **Principle** (frictional coherence, Proposition 3): the venue states `K_f` that admit no
sure profit net of the fee `f`, that is, no portfolio `π` whose profit
`payoff_ω(π) - executionCost_x(π) - fees_f(π)` is strictly positive in every outcome `ω`. -/
def frictionalCoherentSet (f : ℝ≥0) : Set X :=
  {x | ¬ ∃ π, ∀ ω, 0 < M.payoff ω π - M.executionCost x π - M.fees f π}

/-- Frictional coherence at fee level zero is exact coherence: `K_0 = K`. -/
theorem frictionalCoherentSet_zero : M.frictionalCoherentSet 0 = M.coherentSet := by
  simp only [frictionalCoherentSet, coherentSet, M.fees_zero, sub_zero]

/-- On `K_f` no portfolio has a positive guaranteed profit: `V_f(π; x) ≤ 0` for every `π`. The
converse needs finitely many outcomes (`mem_frictionalCoherentSet_iff`): with infinitely many, a
sure profit can have guaranteed profit `0`. -/
theorem guaranteedProfit_nonpos_of_mem {f : ℝ≥0} {x : X} (hx : x ∈ M.frictionalCoherentSet f)
    (π : P) : M.guaranteedProfit f π x ≤ 0 :=
  not_lt.mp fun h ↦ hx ⟨π, fun ω ↦ EReal.coe_pos.mp (h.trans_le (iInf_le _ ω))⟩

/-- With finitely many outcomes, a positive guaranteed profit is the same as a sure profit in the
convention of Section 2: a profit strictly positive in every outcome. -/
theorem guaranteedProfit_pos_iff [Finite Ω] [Nonempty Ω] (f : ℝ≥0) (π : P) (x : X) :
    0 < M.guaranteedProfit f π x ↔
      ∀ ω, 0 < M.payoff ω π - M.executionCost x π - M.fees f π := by
  refine ⟨fun h ω ↦ EReal.coe_pos.mp (h.trans_le (iInf_le _ ω)), fun h ↦ ?_⟩
  obtain ⟨ω₀, hω₀⟩ := Finite.exists_min fun ω ↦ M.payoff ω π - M.executionCost x π - M.fees f π
  exact (EReal.coe_pos.mpr (h ω₀)).trans_le (le_iInf fun ω ↦ EReal.coe_le_coe_iff.mpr (hω₀ ω))

/-- With finitely many outcomes, `K_f` is the set of venue states at which no portfolio has a
positive guaranteed profit, `K_f = {x | ∀ π, V_f(π; x) ≤ 0}`. -/
theorem mem_frictionalCoherentSet_iff [Finite Ω] [Nonempty Ω] (f : ℝ≥0) (x : X) :
    x ∈ M.frictionalCoherentSet f ↔ ∀ π, M.guaranteedProfit f π x ≤ 0 := by
  simp only [frictionalCoherentSet, mem_ofPred_eq, not_exists, ← guaranteedProfit_pos_iff,
    not_lt]

/-- The guaranteed profit decreases as the fee level increases. -/
theorem guaranteedProfit_antitone {f g : ℝ≥0} (hfg : f ≤ g) (π : P) (x : X) :
    M.guaranteedProfit g π x ≤ M.guaranteedProfit f π x :=
  iInf_mono fun _ ↦ EReal.coe_le_coe_iff.mpr (by linarith [M.fees_mono π hfg])

/-- Frictional coherence grows with the fee level: `K_f ⊆ K_g` for `f ≤ g`, since a sure profit
net of the larger fee `g` is a sure profit net of `f`. -/
theorem frictionalCoherentSet_mono {f g : ℝ≥0} (hfg : f ≤ g) :
    M.frictionalCoherentSet f ⊆ M.frictionalCoherentSet g := by
  intro x hx hg
  obtain ⟨π, hπ⟩ := hg
  exact hx ⟨π, fun ω ↦ (hπ ω).trans_le (by linarith [M.fees_mono π hfg])⟩

/-- **Principle**, first inclusion: `K ⊆ K_f`. -/
theorem coherentSet_subset_frictionalCoherentSet (f : ℝ≥0) :
    M.coherentSet ⊆ M.frictionalCoherentSet f := by
  rw [← M.frictionalCoherentSet_zero]
  exact M.frictionalCoherentSet_mono (zero_le : (0 : ℝ≥0) ≤ f)

end ArbitrageMarket

/-- **Principle** (a certificate-search procedure): it runs on its own randomness, a probability
space `(Seed, law)`, maps the venue state `x` to a random portfolio `portfolio x : Seed → P`,
and has the search cost `cost x`. -/
structure SearchProcedure (X P : Type*) where
  /-- The sample space of the procedure's own randomness. -/
  Seed : Type
  /-- The measurable structure of the sample space. -/
  [measurableSpace : MeasurableSpace Seed]
  /-- The law of the procedure's own randomness. -/
  law : Measure Seed
  /-- The law is a probability measure. -/
  [isProbabilityMeasure : IsProbabilityMeasure law]
  /-- The portfolio `A(x)` found in the venue state `x`, as a function of the seed. -/
  portfolio : X → Seed → P
  /-- The search cost `C_A(x)`. -/
  cost : X → ℝ

attribute [instance] SearchProcedure.measurableSpace SearchProcedure.isProbabilityMeasure

/-- The expectation `E[g]` of an extended-real random variable `g` under `μ`: the lower Lebesgue
integral of its positive part minus that of its negative part. It is the Bochner integral for
integrable real `g` (`erealExpectation_coe`). In `EReal`, `⊤ - ⊤ = ⊥`, so an expectation with
both parts infinite counts as `⊥`; the Principle never uses that case, since on `K_f` the
positive part vanishes (`erealExpectation_nonpos`). -/
def erealExpectation {S : Type*} [MeasurableSpace S] (μ : Measure S) (g : S → EReal) : EReal :=
  ((∫⁻ s, (g s).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ s, (-g s).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- For an integrable real random variable, `erealExpectation` is the Bochner integral. -/
theorem erealExpectation_coe {S : Type*} [MeasurableSpace S] {μ : Measure S} {g : S → ℝ}
    (hg : Integrable g μ) :
    erealExpectation μ (fun s ↦ (g s : EReal)) = ((∫ s, g s ∂μ : ℝ) : EReal) := by
  have hpos : ∫⁻ s, ENNReal.ofReal (g s) ∂μ ≠ ⊤ := hg.lintegral_lt_top.ne
  have hneg : ∫⁻ s, ENNReal.ofReal (-g s) ∂μ ≠ ⊤ := hg.neg.lintegral_lt_top.ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg, EReal.coe_sub,
    EReal.coe_ennreal_toReal hpos, EReal.coe_ennreal_toReal hneg, erealExpectation]
  simp only [EReal.real_coe_toENNReal, ← EReal.coe_neg]

/-- An extended-real random variable that is never positive has a nonpositive expectation. -/
theorem erealExpectation_nonpos {S : Type*} [MeasurableSpace S] {μ : Measure S} {g : S → EReal}
    (hg : ∀ s, g s ≤ 0) : erealExpectation μ g ≤ 0 := by
  have h0 : ∫⁻ s, (g s).toENNReal ∂μ = 0 := by
    simp only [EReal.toENNReal_of_nonpos (hg _), lintegral_zero]
  rw [erealExpectation, h0, EReal.coe_ennreal_zero, EReal.sub_nonpos]
  exact EReal.coe_ennreal_nonneg _

/-- An extended-real random variable that is never negative has a nonnegative expectation. -/
theorem erealExpectation_nonneg {S : Type*} [MeasurableSpace S] {μ : Measure S} {g : S → EReal}
    (hg : ∀ s, 0 ≤ g s) : 0 ≤ erealExpectation μ g := by
  have h0 : ∫⁻ s, (-g s).toENNReal ∂μ = 0 := by
    simp only [EReal.toENNReal_of_nonpos (EReal.neg_le_zero.mpr (hg _)), lintegral_zero]
  rw [erealExpectation, h0, EReal.coe_ennreal_zero, sub_zero]
  exact EReal.coe_ennreal_nonneg _

/-- **Principle**: the expected net value `E[V_f(A(x); x) - C_A(x)]` of the procedure `A` in the
venue state `x`, the expectation taken over the procedure's own randomness alone. -/
def SearchProcedure.expectedValue (M : ArbitrageMarket X P Ω) (A : SearchProcedure X P)
    (f : ℝ≥0) (x : X) : EReal :=
  erealExpectation A.law fun r ↦ M.guaranteedProfit f (A.portfolio x r) x - (A.cost x : EReal)

/-- **Principle** (accessible coherence): the venue states
`K_{𝒜,f} = {x | sup_{A ∈ 𝒜} E[V_f(A(x); x) - C_A(x)] ≤ 0}` where no procedure of the class `𝒜`
has a positive expected net value. -/
def ArbitrageMarket.accessibleCoherentSet (M : ArbitrageMarket X P Ω)
    (𝒜 : Set (SearchProcedure X P)) (f : ℝ≥0) : Set X :=
  {x | ⨆ A ∈ 𝒜, A.expectedValue M f x ≤ 0}

/-- **Principle**, second inclusion: with nonnegative search costs, `K_f ⊆ K_{𝒜,f}`. On `K_f`
every guaranteed profit `V_f(π; x)` is nonpositive (`guaranteedProfit_nonpos_of_mem`), so every
procedure's net value `V_f(A(x); x) - C_A(x)` is nonpositive in every draw. -/
theorem ArbitrageMarket.frictionalCoherentSet_subset_accessibleCoherentSet
    (M : ArbitrageMarket X P Ω) {𝒜 : Set (SearchProcedure X P)}
    (hcost : ∀ A ∈ 𝒜, ∀ x, 0 ≤ A.cost x) (f : ℝ≥0) :
    M.frictionalCoherentSet f ⊆ M.accessibleCoherentSet 𝒜 f := by
  intro x hx
  refine iSup₂_le fun A hA ↦ erealExpectation_nonpos fun r ↦ ?_
  rw [EReal.sub_nonpos]
  exact (M.guaranteedProfit_nonpos_of_mem hx _).trans (EReal.coe_nonneg.mpr (hcost A hA x))

/-- **Principle** (accessible arbitrage): with nonnegative search costs,
`K ⊆ K_f ⊆ K_{𝒜,f}`. The inclusions do not need the null procedure in `𝒜`; what the null
procedure adds is `zero_le_iSup_expectedValue_of_isNull`. -/
theorem accessibleArbitrage_principle (M : ArbitrageMarket X P Ω)
    {𝒜 : Set (SearchProcedure X P)} (hcost : ∀ A ∈ 𝒜, ∀ x, 0 ≤ A.cost x) (f : ℝ≥0) :
    M.coherentSet ⊆ M.frictionalCoherentSet f ∧
      M.frictionalCoherentSet f ⊆ M.accessibleCoherentSet 𝒜 f :=
  ⟨M.coherentSet_subset_frictionalCoherentSet f,
    M.frictionalCoherentSet_subset_accessibleCoherentSet hcost f⟩

/-- The null procedure: it costs nothing and returns the null portfolio `0`. -/
def SearchProcedure.IsNull [Zero P] (A : SearchProcedure X P) : Prop :=
  ∀ x, A.cost x = 0 ∧ ∀ r, A.portfolio x r = 0

/-- **Principle** (the null procedure makes the supremum at least zero): if the null portfolio
pays nothing, costs nothing to execute and is charged no fee, and the class `𝒜` contains the
null procedure, then `sup_{A ∈ 𝒜} E[V_f(A(x); x) - C_A(x)] ≥ 0`. -/
theorem zero_le_iSup_expectedValue_of_isNull [Zero P] (M : ArbitrageMarket X P Ω)
    (hpay : ∀ ω, M.payoff ω 0 = 0) (hexec : ∀ x, M.executionCost x 0 = 0)
    (hfee : ∀ f, M.fees f 0 = 0) {𝒜 : Set (SearchProcedure X P)} {A₀ : SearchProcedure X P}
    (hA₀ : A₀ ∈ 𝒜) (hnull : A₀.IsNull) (f : ℝ≥0) (x : X) :
    0 ≤ ⨆ A ∈ 𝒜, A.expectedValue M f x := by
  refine le_trans ?_ (le_iSup₂ (f := fun A _ ↦ A.expectedValue M f x) A₀ hA₀)
  refine erealExpectation_nonneg fun r ↦ ?_
  rw [(hnull x).2 r, (hnull x).1, EReal.coe_zero, sub_zero]
  exact le_iInf fun ω ↦ by simp [hpay, hexec, hfee]

/-- **Principle**: when `𝒜` contains the null procedure, `x ∈ K_{𝒜,f}` exactly when the best
procedure is worth zero. -/
theorem mem_accessibleCoherentSet_iff_of_isNull [Zero P] (M : ArbitrageMarket X P Ω)
    (hpay : ∀ ω, M.payoff ω 0 = 0) (hexec : ∀ x, M.executionCost x 0 = 0)
    (hfee : ∀ f, M.fees f 0 = 0) {𝒜 : Set (SearchProcedure X P)} {A₀ : SearchProcedure X P}
    (hA₀ : A₀ ∈ 𝒜) (hnull : A₀.IsNull) (f : ℝ≥0) (x : X) :
    x ∈ M.accessibleCoherentSet 𝒜 f ↔ ⨆ A ∈ 𝒜, A.expectedValue M f x = 0 :=
  ⟨fun h ↦ le_antisymm h (zero_le_iSup_expectedValue_of_isNull M hpay hexec hfee hA₀ hnull f x),
    fun h ↦ h.le⟩

end AccessibleArbitrage

/-! ### Non-vacuity witnesses -/

section NonVacuity

/-- The triangle quotes of Proposition 10: unit diagonal and pairwise correlations `-1` on three
coordinates, an inconsistent cycle. -/
def triangleQuotes : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1, -1; -1, 1, -1; -1, -1, 1]

/-- The unit vector `(1, 1, 1) / √3`, an eigenvector of `triangleQuotes` for the eigenvalue
`-1`. -/
def triangleEigenvector : Fin 3 → ℝ :=
  fun _ ↦ 1 / Real.sqrt 3

/-- The triangle quotes are symmetric. -/
theorem triangleQuotes_isSymm : triangleQuotes.IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl

/-- The triangle quotes have unit diagonal. -/
theorem triangleQuotes_diag (i : Fin 3) : triangleQuotes i i = 1 := by
  fin_cases i <;> rfl

/-- `(1, 1, 1) / √3` is a unit vector. -/
theorem triangleEigenvector_dotProduct_self :
    triangleEigenvector ⬝ᵥ triangleEigenvector = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [dotProduct, triangleEigenvector, Fin.sum_univ_three]
  rw [div_mul_div_comm, one_mul, h3]
  norm_num

/-- `(1, 1, 1) / √3` is an eigenvector of the triangle quotes for the eigenvalue `-1`. -/
theorem triangleQuotes_mulVec :
    triangleQuotes *ᵥ triangleEigenvector = (-1 : ℝ) • triangleEigenvector := by
  ext i
  fin_cases i <;>
    simp [triangleQuotes, triangleEigenvector, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The triangle quotes are not positive semidefinite. -/
theorem triangleQuotes_not_posSemidef : ¬ triangleQuotes.PosSemidef := by
  intro h
  have := h.dotProduct_mulVec_nonneg triangleEigenvector
  rw [star_trivial, triangleQuotes_mulVec, dotProduct_smul,
    triangleEigenvector_dotProduct_self] at this
  norm_num at this

/-- Non-vacuity of `psdBundle_sureProfit` and `psdBundle_isSeparatingPortfolio`: the triangle
quotes, with unit diagonal, are symmetric with the unit eigenvector `(1, 1, 1) / √3` for the
eigenvalue `-1 < 0`. -/
example : triangleQuotes.IsSymm ∧ (∀ i, triangleQuotes i i = 1) ∧
    triangleEigenvector ⬝ᵥ triangleEigenvector = 1 ∧
    triangleQuotes *ᵥ triangleEigenvector = (-1 : ℝ) • triangleEigenvector ∧ (-1 : ℝ) < 0 :=
  ⟨triangleQuotes_isSymm, triangleQuotes_diag, triangleEigenvector_dotProduct_self,
    triangleQuotes_mulVec, by norm_num⟩

/-- Non-vacuity of `exists_minEigenvector_of_not_posSemidef` and the arbitrage half of
`quoteInconsistency_sureProfit`: the triangle quotes are Hermitian and not positive
semidefinite, so (Proposition 10) they admit no joint distribution. -/
example : triangleQuotes.IsHermitian ∧ ¬ triangleQuotes.PosSemidef ∧
    ¬ SecondMomentQuotesRealizable triangleQuotes :=
  ⟨Matrix.isHermitian_iff_isSymm.mpr triangleQuotes_isSymm, triangleQuotes_not_posSemidef,
    fun h ↦ triangleQuotes_not_posSemidef h.posSemidef⟩

/-- Non-vacuity of `secondMomentGaussian_isWitness`: the identity quotes are positive
semidefinite. -/
example : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef :=
  .one

/-- The closed convex hull of the single payoff `0 : ℝ` is `{0}`. -/
theorem closedConvexHull_range_const_zero :
    closedConvexHull ℝ (range fun _ : Unit ↦ (0 : ℝ)) = {0} := by
  rw [range_const]
  exact subset_antisymm (closedConvexHull_min subset_rfl (convex_singleton 0) isClosed_singleton)
    subset_closedConvexHull

/-- Non-vacuity of `separatingPortfolio_sureProfit` and `exists_separatingPortfolio`: the quote
`1` lies outside the closed convex hull `{0}` of the single payoff `0`. -/
example : (1 : ℝ) ∉ closedConvexHull ℝ (range fun _ : Unit ↦ (0 : ℝ)) := by
  rw [closedConvexHull_range_const_zero]
  norm_num

/-- Non-vacuity of `separatingPortfolio_sureProfit_image`: under the identity security map the
image `{0}` of the hull is closed and omits the quote `1`. -/
example : IsClosed ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) '' closedConvexHull ℝ (range fun _ : Unit ↦ 0)) ∧
    (1 : ℝ) ∉ (LinearMap.id : ℝ →ₗ[ℝ] ℝ) '' closedConvexHull ℝ (range fun _ : Unit ↦ 0) := by
  rw [closedConvexHull_range_const_zero, LinearMap.id_coe, image_id]
  exact ⟨isClosed_singleton, by norm_num⟩

/-- Non-vacuity of `IsSeparatingPortfolio.sureProfit`: the payoff `0` lies in `K = {0}`, and the
portfolio `-1` separates the quote `1` from `K`. -/
example : (∀ _ : Unit, (0 : ℝ) ∈ ({0} : Set ℝ)) ∧ IsSeparatingPortfolio ({0} : Set ℝ) 1 (-1) := by
  refine ⟨fun _ ↦ rfl, ?_⟩
  simp [IsSeparatingPortfolio, infPairingOn]

/-- Non-vacuity of `localSeparation_sureProfit`: the zero cost on `ℝ` has gradient `0`, the
single payoff `1` lies in `K = {1}`, and the portfolio `1` has separating margin `1`, more than
`f ‖1‖ = 0` at fee `0`. -/
example : (∀ _ : Unit, (1 : ℝ) ∈ ({1} : Set ℝ)) ∧ HasGradientAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 ∧
    ((⟪(1 : ℝ), 0⟫ + 0 * ‖(1 : ℝ)‖ : ℝ) : EReal) < infPairingOn ({1} : Set ℝ) 1 := by
  refine ⟨fun _ ↦ rfl, hasGradientAt_const 0 0, ?_⟩
  simp [infPairingOn]

/-- Non-vacuity of `localSeparation_not_sureProfit`, `localSeparation_not_sureProfit_of_worst`
and `localTrade_loss_of_margin_lt_fee`: the zero cost on `ℝ` has gradient `0`; the single outcome
pays `1`, the worst payoff of the portfolio `1`, which is also its infimum over `K = {1}` and over
the closed convex hull of the payoffs; and the unit margin is below the fee `2 ‖1‖ = 2`. -/
example : HasGradientAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 ∧
    infPairingOn ({1} : Set ℝ) 1 = ((⟪(1 : ℝ), 1⟫ : ℝ) : EReal) ∧
    infPairingOn ({1} : Set ℝ) 1 < ((⟪(1 : ℝ), 0⟫ + 2 * ‖(1 : ℝ)‖ : ℝ) : EReal) ∧
    infPairingOn (closedConvexHull ℝ (range fun _ : Unit ↦ (1 : ℝ))) 1 <
      ((⟪(1 : ℝ), 0⟫ + 2 * ‖(1 : ℝ)‖ : ℝ) : EReal) ∧
    ⟪(1 : ℝ), 1⟫ - ⟪(1 : ℝ), 0⟫ < 2 * ‖(1 : ℝ)‖ := by
  have h1 : infPairingOn ({1} : Set ℝ) 1 = ((⟪(1 : ℝ), 1⟫ : ℝ) : EReal) := by
    simp [infPairingOn]
  have h2 : infPairingOn (closedConvexHull ℝ (range fun _ : Unit ↦ (1 : ℝ))) 1 =
      ((⟪(1 : ℝ), 1⟫ : ℝ) : EReal) :=
    infPairingOn_closedConvexHull_eq (ω₀ := ()) fun _ ↦ le_rfl
  have h3 : ⟪(1 : ℝ), 1⟫ < ⟪(1 : ℝ), 0⟫ + 2 * ‖(1 : ℝ)‖ := by
    norm_num [Real.inner_apply]
  refine ⟨hasGradientAt_const 0 0, h1, ?_, ?_, by linarith⟩
  · rw [h1]
    exact EReal.coe_lt_coe_iff.mpr h3
  · rw [h2]
    exact EReal.coe_lt_coe_iff.mpr h3

/-- A market for the non-vacuity witnesses of the Principle: one venue state, a scalar position
`π`, two outcomes paying `π` and `-π`, no execution cost, and proportional fees `f |π|`. -/
def coinFlipMarket : ArbitrageMarket Unit ℝ Bool where
  payoff ω π := if ω then π else -π
  executionCost _ _ := 0
  fees f π := f * |π|
  fees_zero π := by simp
  fees_mono π := fun _ _ hfg ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hfg) (abs_nonneg π)

/-- The null procedure for `coinFlipMarket`: no randomness, no cost, the null position. -/
def coinFlipNullProcedure : SearchProcedure Unit ℝ where
  Seed := Unit
  law := Measure.dirac ()
  portfolio _ _ := 0
  cost _ := 0

/-- A costly procedure for `coinFlipMarket`: it always buys one unit, at search cost one. -/
def coinFlipCostlyProcedure : SearchProcedure Unit ℝ where
  Seed := Unit
  law := Measure.dirac ()
  portfolio _ _ := 1
  cost _ := 1

/-- Non-vacuity of `accessibleArbitrage_principle` and `zero_le_iSup_expectedValue_of_isNull`:
the class of the two procedures has nonnegative search costs and contains the null procedure,
and the null position of `coinFlipMarket` pays nothing, costs nothing and is charged no fee. -/
example : (∀ A ∈ ({coinFlipNullProcedure, coinFlipCostlyProcedure} : Set (SearchProcedure Unit ℝ)),
      ∀ x, 0 ≤ A.cost x) ∧
    coinFlipNullProcedure ∈
      ({coinFlipNullProcedure, coinFlipCostlyProcedure} : Set (SearchProcedure Unit ℝ)) ∧
    coinFlipNullProcedure.IsNull ∧ (∀ ω, coinFlipMarket.payoff ω 0 = 0) ∧
    (∀ x, coinFlipMarket.executionCost x 0 = 0) ∧ ∀ f, coinFlipMarket.fees f 0 = 0 := by
  refine ⟨?_, mem_insert _ _, fun _ ↦ ⟨rfl, fun _ ↦ rfl⟩,
    fun ω ↦ by cases ω <;> simp [coinFlipMarket], fun _ ↦ rfl, fun f ↦ by simp [coinFlipMarket]⟩
  rintro A (rfl | rfl) x
  · exact le_rfl
  · exact zero_le_one

/-- A market with the outcomes `t > 0`, a scalar position `π` paying `t π` at no execution cost,
and proportional fees `f |π|`. -/
def positiveOutcomeMarket : ArbitrageMarket Unit ℝ {t : ℝ // 0 < t} where
  payoff t π := t * π
  executionCost _ _ := 0
  fees f π := f * |π|
  fees_zero π := by simp
  fees_mono π := fun _ _ hfg ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hfg) (abs_nonneg π)

/-- With infinitely many outcomes, exact coherence (no sure profit) is strictly stronger than
`∀ π, V_0(π; x) ≤ 0`: in `positiveOutcomeMarket` no portfolio has a positive guaranteed profit,
yet the position `1` pays `t > 0` in every outcome `t`, so the venue state is not in `K`. -/
example : (∀ π, positiveOutcomeMarket.guaranteedProfit 0 π () ≤ 0) ∧
    () ∉ positiveOutcomeMarket.coherentSet := by
  refine ⟨fun π ↦ ?_, fun h ↦ h ⟨1, fun t ↦ ?_⟩⟩
  · by_contra hpos
    obtain ⟨r, hr0, hrV⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp hpos)
    have hr : 0 < r := EReal.coe_pos.mp hr0
    have hd : 0 < 2 * (|π| + 1) := by positivity
    set t : ℝ := r / (2 * (|π| + 1))
    have ht : 0 < t := div_pos hr hd
    have hle := EReal.coe_lt_coe_iff.mp (hrV.trans_le (iInf_le _ (⟨t, ht⟩ : {t : ℝ // 0 < t})))
    simp only [positiveOutcomeMarket, NNReal.coe_zero, zero_mul, sub_zero] at hle
    have hcancel : t * (2 * (|π| + 1)) = r := div_mul_cancel₀ r hd.ne'
    have hπ : t * π ≤ t * |π| := mul_le_mul_of_nonneg_left (le_abs_self π) ht.le
    nlinarith
  · simpa [positiveOutcomeMarket] using t.property

end NonVacuity

end Papers.arxiv_2611_00502
