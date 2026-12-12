/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.UniformInverseLimit
public import Papers.arxiv_2611_30220.UniformAncillaSharpness
public import Papers.arxiv_2611_30220.BinaryPureHelstrom

/-! # Bounds with a maximally mixed ancillary state (Corollary 26) -/

public section
noncomputable section
namespace Papers.arxiv_2611_30220.AncillaLimit

open Matrix Filter Set Measurement Pinching Ancilla ClassicalCurve ConditionalContinuity
open Representations Quadratic
open scoped MatrixOrder ComplexOrder Topology Kronecker

variable {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

/-- Conditional subentropy after adjoining a maximally mixed ancilla with k+1 levels. -/
@[expose] def extendedQ (A : X → Matrix D D ℂ) (k : ℕ) :=
  conditionalQ (fun i ↦ A i ⊗ₖ uniformMatrix (Fin (k+1)))

theorem uniform_range (m : ℕ) (hn : Fintype.card X = m + 2) (p : X → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates X)) (S : X → Matrix D D ℂ)
    (hs : ∀ i, (S i).PosSemidef ∧ (S i).trace = 1) (k : ℕ) :
    extendedQ (signalBlocks p S) k ∈ calibratedCurveRange (uniformMatrix (Fin (k+1))) m := by
  obtain ⟨ha, ht⟩ := blocks_density p hp S hs
  obtain ⟨hu, htu⟩ := uniformMatrix_density (Fin (k+1))
  have h := calibrated_optimal_bound _ hu htu m hn _ ha ht
  have hr := optimal_error_range m hn p hp S hs
  exact ⟨h.1, h.2.trans (calibratedPhi_le_uniform_max _ hu htu m ⟨hr.1, hr.2.trans
    (uniformError_mem m).2⟩)⟩

/-- The calibrated inverse at the actually observed extended conditional subentropy. -/
@[expose] def ensembleCalibratedInverse (m : ℕ) (hn : Fintype.card X = m + 2) (p : X → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates X)) (S : X → Matrix D D ℂ)
    (hs : ∀ i, (S i).PosSemidef ∧ (S i).trace = 1) (k : ℕ) :=
  calibratedPhiInverse (uniformMatrix (Fin (k+1))) (uniformMatrix_density _).1
    (uniformMatrix_density _).2 m _ (uniform_range m hn p hp S hs k)

/-- For each normalized ensemble the scaled statistic and the calibrated inverse converge,
including pure and singular endpoint states. The bound at each dimension has sharp slope. -/
theorem uniform_ancilla_corollary (m : ℕ) (hn : Fintype.card X = m + 2) (p : X → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates X)) (S : X → Matrix D D ℂ)
    (hs : ∀ i, (S i).PosSemidef ∧ (S i).trace = 1) :
    let A := signalBlocks p S
    let e := 1 - guessingProbability A
    (∀ k : ℕ, 0 ≤ extendedQ A k ∧ extendedQ A k ≤ calibratedPhi (uniformMatrix (Fin (k+1))) m e ∧
      calibratedPhi (uniformMatrix (Fin (k+1))) m e ≤ e / (k+1 : ℕ)) ∧
    (∀ k : ℕ, Tendsto (fun r ↦ calibratedPhi (uniformMatrix (Fin (k+1))) m r / r)
      (𝓝[>] 0) (𝓝 (1 / (k+1 : ℕ) : ℝ))) ∧
    Tendsto (fun k : ℕ ↦ ((k+1 : ℕ) : ℝ) * extendedQ A k) atTop (𝓝 (statistic A)) ∧
    Tendsto (ensembleCalibratedInverse m hn p hp S hs) atTop (𝓝 (inverse m (statistic A))) := by
  let A := signalBlocks p S
  obtain ⟨ha, ht⟩ := blocks_density p hp S hs
  have hstat := uniform_ancilla_conditional_tendsto A ha ht
  simp only [blockConditionalQ_eq] at hstat
  have hrt : ∑ i, (A i).trace.re = 1 := by
    simpa only [A, Matrix.trace_sum, Complex.re_sum, Complex.one_re] using congrArg Complex.re ht
  have hc := optimal_error_bound m hn A ha hrt
  have hc' := hc.2.1.trans (curve_le_max m _)
  obtain ⟨hi, hi'⟩ := inverse_spec m _ ⟨hc.1, hc'⟩
  have heq : radius m = uniformError m := by
    unfold radius uniformError
    push_cast
    field_simp
    ring
  rw [heq] at hi
  refine ⟨?_, ?_, hstat, ?_⟩
  · intro k
    obtain ⟨hu, htu⟩ := uniformMatrix_density (Fin (k+1))
    have h := calibrated_optimal_bound _ hu htu m hn A ha ht
    exact ⟨h.1, h.2, by simpa only [Fintype.card_fin] using
      maximallyMixed_calibratedPhi_le (Fin (k+1)) m (optimal_error_range m hn p hp S hs)⟩
  · intro k
    simpa only [Fintype.card_fin] using maximallyMixed_calibratedPhi_div_error_tendsto (Fin (k+1)) m
  · apply uniform_inverse_at_curve_tendsto m (extendedQ A) (uniform_range m hn p hp S hs) hi
    rw [hi']
    exact hstat

/-- For binary pure signals the calibrated inverse converges to the exact Helstrom error,
also at zero prior and unit overlap. -/
theorem binary_pure_calibrated_inverse_helstrom {p : ℝ} (hp : p ∈ Icc 0 1) (v w : D → ℂ)
    (hv : amplitude v v = 1) (hw : amplitude w w = 1) :
    Tendsto (ensembleCalibratedInverse 0 (by decide : Fintype.card (Fin 2) = 0 + 2)
      (Helstrom.binaryPrior p) (mem_simplexWeights.mpr
        ⟨Helstrom.binary_prior_nonneg hp, Helstrom.binary_prior_sum p⟩)
      (Helstrom.purePair v w) (Helstrom.purePair_density v w hv hw)) atTop
      (𝓝 (1 - guessingProbability (Helstrom.binaryBlocks p v w))) := by
  obtain ⟨_, _, _, hinverse⟩ :=
    uniform_ancilla_corollary 0 (by decide : Fintype.card (Fin 2) = 0 + 2)
      (Helstrom.binaryPrior p) (mem_simplexWeights.mpr
        ⟨Helstrom.binary_prior_nonneg hp, Helstrom.binary_prior_sum p⟩)
      (Helstrom.purePair v w) (Helstrom.purePair_density v w hv hw)
  exact (Helstrom.binary_pure_quadratic_exact hp v w hv hw).2.1 ▸ hinverse

end Papers.arxiv_2611_30220.AncillaLimit
