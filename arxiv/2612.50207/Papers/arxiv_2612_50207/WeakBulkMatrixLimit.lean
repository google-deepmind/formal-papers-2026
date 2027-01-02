/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WeakBulkScalarCompact
public import Papers.arxiv_2612_50207.WeakBulkEntryFunctional
public import Papers.arxiv_2612_50207.WeakBulkEmpiricalModes
public import Papers.arxiv_2612_50207.CutoffSmoothedTrace
public import Papers.arxiv_2612_50207.Tuning
import Mathlib.Tactic

/-! # A common positive matrix-valued limit from the four exterior transforms -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix MeasureTheory Set WithLp
open scoped Topology BoundedContinuousFunction NNReal Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
local notation "I" => Set.Icc (-1 : ℝ) 1

private theorem bulk_abs_entry_le (A : Two) (i j : Fin 2) : |A i j| ≤ ‖A‖ := by
  let v := EuclideanSpace.single j (1 : ℝ)
  let w := toLp 2 (A *ᵥ ofLp v)
  have h₁ : |w i| ≤ ‖w‖ := PiLp.norm_apply_le w i
  have h₂ : ‖w‖ ≤ ‖A‖*‖v‖ := A.l2_opNorm_mulVec v
  simpa [v, w, EuclideanSpace.single, PiLp.ofLp_single, PiLp.norm_single] using h₁.trans h₂

/-- Common deterministic exterior transform limits identify a common global matrix weak
law for the two samples. The limiting matrix measure is positive on every Borel set
and has a finite trace measure. Eigenvalues are counted with their matrix weights. -/
theorem weightedBulk_weakLimit_of_transforms {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (S : Bool → ∀ n, Ω n → Matrix (Fin (p n) ⊕ Fin (q n)) (Fin (p n) ⊕ Fin (q n)) ℝ)
    (xn yn : ℕ → ℝ) (hdim : ∃ M : ℝ≥0, ∀ᶠ n in atTop, ((p n+q n:ℕ):ℝ)/n ≤ M)
    (hPSD : ∀ᶠ n in atTop, ∀ c ω, (S c n ω).PosSemidef)
    (hpen : ∀ᶠ n in atTop, 0 < xn n ∧ 0 < yn n)
    (G : ℝ → Two) (hres : ∀ c t, 1 < t → TendsToZeroInProbability P (fun n ω ↦
      ‖ridgeMatrixTraceTest n (S c n ω) (xn n) (yn n) (fun z ↦ (t-z)⁻¹) - G t‖)) :
    ∃ (μ : VectorMeasure ℝ Two) (ν : Measure ℝ), IsFiniteMeasure ν ∧
      (∀ s, MeasurableSet s → (μ s).PosSemidef) ∧
      (∀ s, MeasurableSet s → (μ s).trace = ν.real s) ∧
      ∀ c, HasRidgeMatrixWeakLimit P (S c) xn yn μ := by
  obtain ⟨M,hM⟩ := hdim
  let K := {π : FiniteMeasure BulkMarkedMode | π.mass ≤ M}
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace BulkMarkedMode M)
  let m (c : Bool) (n : ℕ) (ω : Ω n) : K := bulkEmpiricalModes M n (S c n ω) (xn n) (yn n)
  let J := Ioi (1:ℝ) × Fin 2 × Fin 2
  let obs (a : J) : C(K,ℝ) := bulkMarkedEntryTest M (bulkResolventKernel a.1) a.2.1 a.2.2
  let L (a : J) := G a.1.val a.2.1 a.2.2
  have eqn (c : Bool) (f : C(I,ℝ)) (g : ℝ → ℝ) (hfg : ∀ z, f z = g (z:ℝ)) (i j : Fin 2) :
      ∀ᶠ n in atTop, ∀ ω, bulkMarkedEntryTest M f i j (m c n ω) =
        ridgeMatrixTraceTest n (S c n ω) (xn n) (yn n) g i j := by
    filter_upwards [hPSD,hpen,hM] with n hn hp hd
    exact fun ω ↦ bulkEmpiricalModes_integral M n (S c n ω) (hn c ω) hp.1 hp.2 hd f g hfg i j
  have hcoord (c : Bool) (a : J) : TendsToZeroInProbability P (fun n ω ↦ obs a (m c n ω) - L a) := by
    intro ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hres c a.1.val a.1.property ε hε) (.of_forall fun _ ↦ zero_le)
    filter_upwards [eqn c (bulkResolventKernel a.1) (fun z ↦ (a.1.val-z)⁻¹) (fun _ ↦ rfl)
      a.2.1 a.2.2] with n hn
    apply measure_mono
    intro ω hω
    change ε ≤ |bulkMarkedEntryTest M _ _ _ (m c n ω) - G a.1.val a.2.1 a.2.2| at hω
    rw [hn ω] at hω
    exact (hω.trans (bulk_abs_entry_le (_ - G a.1.val) a.2.1 a.2.2)).trans (le_abs_self _)
  obtain ⟨π,hπ,htest⟩ := common_limit_of_compact_test_fiber P m obs L hcoord
  let π₀ := (π.val : Measure BulkMarkedMode)
  refine ⟨bulkMarkedMatrixMeasure π₀,bulkMarkedTraceMeasure π₀,inferInstance,
    bulkMarkedMatrixMeasure_posSemidef π₀,bulkMarkedMatrixMeasure_trace π₀,?_⟩
  intro c
  apply HasRidgeMatrixWeakLimit.of_entries
  intro f i j
  let fi : C(I,ℝ) := ⟨fun z ↦ f z.val,f.continuous.comp continuous_subtypeVal⟩
  have hl := htest c (bulkMarkedEntryTest M fi i j) (fun σ hσ ↦
    bulkMarkedEntryTest_eq_of_resolvents M σ π i j
      (fun t ↦ (hσ (t,i,j)).trans (hπ (t,i,j)).symm) fi)
  intro ε hε
  apply (hl ε hε).congr'
  filter_upwards [eqn c fi f (fun _ ↦ rfl) i j] with n hn
  congr 1
  ext ω
  change (ε ≤ |bulkMarkedEntryTest M fi i j (m c n ω) - bulkMarkedEntryTest M fi i j π|) ↔ _
  rw [hn ω,bulkMarkedMatrixMeasure_integral_entry π₀ f i j]
  rfl

end Papers.arxiv_2612_50207
