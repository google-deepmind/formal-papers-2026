/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WeakBulkMarkedMeasure
public import Papers.arxiv_2612_50207.WeakBulkResolventDensity
import Mathlib.Tactic

/-! # Continuous entry tests for distributions of weighted spectral modes -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory Set
open scoped Topology BoundedContinuousFunction Matrix.Norms.L2Operator MatrixOrder NNReal

local notation "I" => Set.Icc (-1 : ℝ) 1

private noncomputable def weightEntry (i j : Fin 2) : C(BulkMarkedMode, ℝ) :=
  ⟨fun a ↦ a.2.val i j, (entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous.comp
    (continuous_subtypeVal.comp continuous_snd)⟩

private noncomputable def markedTest (f : C(I, ℝ)) (i j : Fin 2) :
    C(BulkMarkedMode, ℝ) :=
  ⟨fun a ↦ f a.1 * weightEntry i j a, (f.continuous.comp continuous_fst).mul
    (weightEntry i j).continuous⟩

/-- Integration of a continuous root test against one entry of the marked weight. -/
noncomputable def bulkMarkedEntryTest (M : ℝ≥0) (f : C(I, ℝ)) (i j : Fin 2) :
    C({π : FiniteMeasure BulkMarkedMode // π.mass ≤ M}, ℝ) :=
  ⟨fun π ↦ ∫ a : BulkMarkedMode, f a.1 * a.2.val i j ∂(π.val : Measure BulkMarkedMode),
    by
      let F : C(BulkMarkedMode, ℝ) := ⟨fun a ↦ f a.1 * a.2.val i j,
        (f.continuous.comp continuous_fst).mul
          ((entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous.comp
            (continuous_subtypeVal.comp continuous_snd))⟩
      exact (FiniteMeasure.continuous_integral_of_compactSpace F).comp continuous_subtypeVal⟩

private noncomputable def entryFunctional (π : FiniteMeasure BulkMarkedMode) (i j : Fin 2) :
    C(I, ℝ) →L[ℝ] ℝ := by
  let w := weightEntry i j
  let J (f : C(I, ℝ)) := markedTest f i j
  have hint (f : C(I,ℝ)) := (BoundedContinuousFunction.mkOfCompact (J f)).integrable
    (π : Measure BulkMarkedMode)
  apply LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ a : BulkMarkedMode, f a.1 * w a ∂(π : Measure BulkMarkedMode)
      map_add' := by
        intro f g
        change (∫ a : BulkMarkedMode, (f a.1 + g a.1) * w a ∂π) = _
        simp_rw [add_mul]
        exact integral_add (hint f) (hint g)
      map_smul' := by
        intro c f
        change (∫ a : BulkMarkedMode, (c * f a.1) * w a ∂π) = _
        simp_rw [mul_assoc]
        exact integral_const_mul c _ }
    ((π : Measure BulkMarkedMode).real univ * ‖w‖)
  intro f
  have hnorm : ‖J f‖ ≤ ‖w‖ * ‖f‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro a
    change ‖f a.1 * w a‖ ≤ _
    rw [norm_mul, mul_comm ‖w‖]
    exact mul_le_mul (f.norm_coe_le_norm _) (w.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  exact ((BoundedContinuousFunction.mkOfCompact (J f)).norm_integral_le_mul_norm _).trans
    ((mul_le_mul_of_nonneg_left hnorm ENNReal.toReal_nonneg).trans_eq (mul_assoc ..).symm)

/-- Agreement on exterior resolvents implies agreement on all continuous root tests,
entry by entry, even when an off-diagonal weight changes sign. -/
theorem bulkMarkedEntryTest_eq_of_resolvents (M : ℝ≥0)
    (π σ : {π : FiniteMeasure BulkMarkedMode // π.mass ≤ M}) (i j : Fin 2)
    (h : ∀ t : Ioi (1 : ℝ), bulkMarkedEntryTest M (bulkResolventKernel t) i j π =
      bulkMarkedEntryTest M (bulkResolventKernel t) i j σ) (f : C(I, ℝ)) :
    bulkMarkedEntryTest M f i j π = bulkMarkedEntryTest M f i j σ := by
  let L := entryFunctional π.val i j - entryFunctional σ.val i j
  have hker : Submodule.span ℝ (range bulkResolventKernel) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact sub_eq_zero.mpr (h t)
  have hcl := Submodule.topologicalClosure_minimal _ hker L.isClosed_ker
  rw [bulkResolventKernel_closedSpan] at hcl
  exact sub_eq_zero.mp (hcl (show f ∈ (⊤ : Submodule ℝ C(I,ℝ)) from trivial))

end Papers.arxiv_2612_50207
