/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.CompanionColumnRank
public import Papers.arxiv_2612_42617.WhitenedCovariance
import Mathlib.Probability.ProductMeasure

/-! # Gaussian columns of a standardized design and deleted companions -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- The unweighted column of the design as a Euclidean vector in sample space. -/
def standardDesignColumn (X : Design n p) (i : Fin p) : Feature n :=
  WithLp.toLp 2 ((designMatrix X).col i)

/-- The normalized companion formed from the weighted columns other than `i`. -/
noncomputable def deletedWeightedCompanion (X : Design n p) (γ : Fin p → ℝ) (i : Fin p) :
    Covariance n :=
  leaveOneCompanion (sqrtWeightedColumns (designMatrix X) γ) (n : ℝ)⁻¹ i

@[fun_prop]
theorem measurable_standardDesignColumn (n : ℕ) (i : Fin p) :
    Measurable (fun X : Design n p => standardDesignColumn X i) := by
  change Measurable (fun X : Design n p => WithLp.toLp 2 (fun a => (X a).ofLp i))
  fun_prop

@[fun_prop]
theorem measurable_deletedWeightedCompanion (n : ℕ) (γ : Fin p → ℝ) (i : Fin p) :
    Measurable (fun X : Design n p => deletedWeightedCompanion X γ i) := by
  apply Continuous.measurable
  apply continuous_matrix
  intro a b
  simp only [deletedWeightedCompanion, leaveOneCompanion, Matrix.smul_apply,
    smul_eq_mul, Matrix.sum_apply,
    vecMulVec_apply, col_apply, sqrtWeightedColumns, designMatrix, of_apply]
  fun_prop

/-- Grouping a single product of independent Gaussian entries into Euclidean rows. -/
private theorem gaussianEntries_rows (n p : ℕ) :
    MeasurePreserving (fun e : Fin n × Fin p → ℝ => fun a => WithLp.toLp 2 (fun j => e (a, j)))
      (Measure.pi fun _ => gaussianReal 0 1) (gaussianRows n (1 : Covariance p)) := by
  have hc : MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin p) ℝ)
      (Measure.pi fun _ => gaussianReal 0 1)
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1) :=
    ⟨(MeasurableEquiv.curry ..).measurable, by
      simpa only [Measure.infinitePi_eq_pi] using
        Measure.infinitePi_map_curry (fun (_ : Fin n) (_ : Fin p) => gaussianReal 0 1)⟩
  have hrow : MeasurePreserving (WithLp.toLp 2 : (Fin p → ℝ) → Feature p)
      (Measure.pi fun _ => gaussianReal 0 1) (multivariateGaussian 0 (1 : Covariance p)) :=
    ⟨by fun_prop, by rw [multivariateGaussian_zero_one, map_pi_eq_stdGaussian]⟩
  exact (measurePreserving_pi _ _ (fun _ : Fin n => hrow)).comp hc

/-- Transposing a standardized Gaussian design gives independent standard Gaussian columns. -/
theorem standardDesignColumns_measurePreserving (n p : ℕ) :
    MeasurePreserving (fun X : Design n p => standardDesignColumn X)
      (gaussianRows n (1 : Covariance p)) (gaussianRows p (1 : Covariance n)) := by
  have hm : Measurable (fun X : Design n p => standardDesignColumn X) :=
    Measurable.of_eval (measurable_standardDesignColumn n)
  refine ⟨hm, ?_⟩
  rw [← (gaussianEntries_rows n p).map_eq, Measure.map_map hm (gaussianEntries_rows n p).measurable]
  have hs := measurePreserving_piCongrLeft (fun _ : Fin p × Fin n => gaussianReal 0 1)
    (Equiv.prodComm (Fin n) (Fin p))
  exact ((gaussianEntries_rows p n).comp hs).map_eq

/-- Each actual unscaled column of the design has the standard Gaussian law in sample space. -/
theorem standardDesignColumn_hasLaw (n : ℕ) (i : Fin p) :
    HasLaw (fun X : Design n p => standardDesignColumn X i)
      (stdGaussian (Feature n)) (gaussianRows n (1 : Covariance p)) := by
  rw [← multivariateGaussian_zero_one]
  exact ((measurePreserving_eval (fun _ : Fin p => multivariateGaussian 0 (1 :
    Covariance n)) i).comp
    (standardDesignColumns_measurePreserving n p)).hasLaw

/-- A deleted companion uses precisely the other columns, independently of the held-out column. -/
theorem deletedWeightedCompanion_indep_column (n : ℕ) (γ : Fin p → ℝ) (i : Fin p) :
    IndepFun (fun X : Design n p => deletedWeightedCompanion X γ i)
      (fun X => standardDesignColumn X i) (gaussianRows n (1 : Covariance p)) := by
  classical
  let S := Finset.univ.erase i
  have hind : iIndepFun (fun j (X : Design n p) => standardDesignColumn X j)
      (gaussianRows n (1 : Covariance p)) := by
    apply (iIndepFun_iff_hasLaw_pi_pi (standardDesignColumn_hasLaw n)).mpr
    simpa only [gaussianRows, multivariateGaussian_zero_one] using
      (standardDesignColumns_measurePreserving n p).hasLaw
  have hsep := hind.indepFun_finset S {i} (by simp [S]) (measurable_standardDesignColumn n)
  let F (cols : S → Feature n) : Covariance n :=
    (n : ℝ)⁻¹ • ∑ j : S, vecMulVec (fun a => Real.sqrt (γ j) * (cols j).ofLp a)
      (fun b => Real.sqrt (γ j) * (cols j).ofLp b)
  have hF : Measurable F := by
    apply Continuous.measurable
    apply continuous_matrix
    intro a b
    unfold F
    fun_prop
  have hcomp := hsep.comp hF (measurable_pi_apply (⟨i, by simp⟩ : ({i} : Finset (Fin p))))
  have heq (X : Design n p) :
      F (fun j : S => standardDesignColumn X j) = deletedWeightedCompanion X γ i := by
    unfold F deletedWeightedCompanion leaveOneCompanion
    congr 1
    exact Finset.sum_coe_sort S (fun j => vecMulVec ((sqrtWeightedColumns (designMatrix X) γ).col j)
      ((sqrtWeightedColumns (designMatrix X) γ).col j))
  simpa only [Function.comp_def, heq] using hcomp

end Papers.arxiv_2612_42617
