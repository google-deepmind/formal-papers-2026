/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompactScoreCorrelation
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic

/-! # Finite identities used in the simulation studies -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Independent views with finite second moments have zero cross-covariance. -/
theorem crossCovarianceMatrix_eq_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p q : ℕ} {X : Ω → Fin p → ℝ} {Y : Ω → Fin q → ℝ}
    (hind : IndepFun X Y μ) (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 μ)
    (hY : ∀ k, MemLp (fun ω ↦ Y ω k) 2 μ) :
    Matrix.of (fun j k ↦ covariance (fun ω ↦ X ω j) (fun ω ↦ Y ω k) μ) = 0 := by
  ext j k
  exact (hind.comp (measurable_pi_apply j) (measurable_pi_apply k)).covariance_eq_zero (hX j) (hY k)

/-- With zero population cross-covariance all fits have zero fresh-score squared correlation. -/
theorem scoreCorrSq_zero_crossCovariance {p q : ℕ} (Sxx : Matrix (Fin p) (Fin p) ℝ)
    (Syy : Matrix (Fin q) (Fin q) ℝ) (a : Fin p → ℝ) (b : Fin q → ℝ) :
    scoreCorrSq Sxx 0 Syy a b = 0 := by simp [scoreCorrSq]

/-- Under the null, grid regret is identically zero for any choice based on the training data.
The fitted directions and the selection rule are arbitrary, including at ties. -/
theorem null_grid_regret {D K : Type*} {p q : ℕ} (G : Finset K) (hne : G.Nonempty)
    (Sxx : Matrix (Fin p) (Fin p) ℝ) (Syy : Matrix (Fin q) (Fin q) ℝ)
    (a : D → K → Fin p → ℝ) (b : D → K → Fin q → ℝ) (choose : D → ↥G) (d : D) :
    let Q := fun k ↦ scoreCorrSq Sxx 0 Syy (a d k) (b d k)
    G.sup' hne Q - Q (choose d).val = 0 := by
  simp [scoreCorrSq_zero_crossCovariance, Finset.sup'_const]

/-- Evaluating both members of every pair gives the same multiset of selected penalties
under own-data and partner-data selection, including all repetitions of a penalty. -/
theorem pairedSelection_multiset_eq {I K : Type*} [Fintype I] (selected : I × Bool → K) :
    Finset.univ.val.map (fun u : I × Bool ↦ selected (u.1, !u.2)) =
      Finset.univ.val.map selected := by
  let swap : I × Bool ≃ I × Bool :=
    { toFun := fun u ↦ (u.1, !u.2)
      invFun := fun u ↦ (u.1, !u.2)
      left_inv := by rintro ⟨i, b⟩; simp
      right_inv := by rintro ⟨i, b⟩; simp }
  change Finset.univ.val.map (selected ∘ swap) = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- The signed corrected correlation, with the same zero convention as the squared estimate. -/
noncomputable def reportedSignedCorrelation (s : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    ℝ :=
  if 0 < s ∧ 0 < H 0 0 ∧ 0 < H 1 1 then H 0 1 / Real.sqrt (H 0 0 * H 1 1) else 0

theorem reportedSignedCorrelation_sq (s : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    reportedSignedCorrelation s H ^ 2 = reportedCovarianceCorrSq s H := by
  by_cases h : 0 < s ∧ 0 < H 0 0 ∧ 0 < H 1 1
  · simp [reportedSignedCorrelation, reportedCovarianceCorrSq, h, covarianceCorrSq, div_pow,
      Real.sq_sqrt (mul_nonneg h.2.1.le h.2.2.le)]
  · simp [reportedSignedCorrelation, reportedCovarianceCorrSq, h]

/-- The mean of the reported squared correlations is the squared mean signed correlation plus
its empirical variance, with the same sample size in both denominators. -/
theorem reportedCorrSq_empirical_second_moment {N : ℕ} (hN : 0 < N) (s : Fin N → ℝ)
    (H : Fin N → Matrix (Fin 2) (Fin 2) ℝ) :
    let r := fun i ↦ reportedSignedCorrelation (s i) (H i)
    let m := (∑ i, r i) / N
    (∑ i, reportedCovarianceCorrSq (s i) (H i)) / N =
      m ^ 2 + (∑ i, (r i - m) ^ 2) / N := by
  intro r m
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs : (∑ i, r i) = (N : ℝ) * m := by
    dsimp [m]
    field_simp
  have hv : (∑ i, (r i - m) ^ 2) = (∑ i, r i ^ 2) - (N : ℝ) * m ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hs]
    ring
  rw [hv]
  simp_rw [← reportedSignedCorrelation_sq]
  change (∑ i, r i ^ 2) / N = _
  field_simp
  ring

/-- Equation (bandwidth-error-decomposition). The first term changes the bandwidth for the
same fitted penalty, and the second evaluates the first bandwidth at two selected penalties. -/
theorem bandwidth_error_decomposition {K : Type*} (estimate₁ estimate₂ target : K → ℝ)
    (chosen₁ chosen₂ : K) :
    let e₁ := fun k ↦ estimate₁ k - target k
    let e₂ := fun k ↦ estimate₂ k - target k
    e₁ chosen₁ - e₂ chosen₂ =
      (e₁ chosen₂ - e₂ chosen₂) + (e₁ chosen₁ - e₁ chosen₂) := by
  dsimp
  ring

end Papers.arxiv_2612_50207
