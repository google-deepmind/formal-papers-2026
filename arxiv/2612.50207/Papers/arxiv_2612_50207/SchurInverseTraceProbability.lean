/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SchurRootProbability
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! # Convergence of the trace of the inverse exterior Schur complement -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix MeasureTheory Set
open scoped Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Entrywise convergence of finite matrices to an invertible limit gives convergence
of the inverse trace. The sample spaces and measures may vary with the sample size. -/
theorem inverse_trace_tendsToZero_of_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ∀ n, Measure (Ω n)) (A : ∀ n, Ω n → Matrix ι ι ℝ) (M : Matrix ι ι ℝ)
    (hM : M.det ≠ 0)
    (h : ∀ i j, TendsToZeroInProbability P (fun n ω ↦ A n ω i j - M i j)) :
    TendsToZeroInProbability P (fun n ω ↦ ((A n ω)⁻¹).trace - (M⁻¹).trace) := by
  let vec (D : Matrix ι ι ℝ) (k : ι × ι) := D k.1 k.2
  let mat (v : ι × ι → ℝ) : Matrix ι ι ℝ := fun i j ↦ v (i,j)
  have hmat : Continuous mat := continuous_matrix (fun i j ↦ continuous_apply (i,j))
  have hr : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
  have hi : ContinuousAt Inv.inv M := continuousAt_matrix_inv M (hr.symm ▸ continuousAt_inv₀ hM)
  have htr : Continuous (Matrix.trace (R := ℝ) (n := ι)) := continuous_id.matrix_trace
  have hf : ContinuousAt (fun v ↦ ((mat v)⁻¹).trace) (vec M) :=
    htr.continuousAt.comp (hi.comp hmat.continuousAt)
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp hf ε hε
  let bad (k : ι × ι) n := {ω | δ ≤ |A n ω k.1 k.2 - M k.1 k.2|}
  have hs : Tendsto (fun n ↦ ∑ k, P n (bad k n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun (k : ι × ι) _ ↦ h k.1 k.2 δ hδ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ ↦ zero_le)
  intro n
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le (P n) (fun k ↦ bad k n))
  intro ω hω
  rw [mem_iUnion]
  by_contra! hn
  have hv : dist (vec (A n ω)) (vec M) < δ := by
    rw [dist_eq_norm, pi_norm_lt_iff hδ]
    exact fun k ↦ lt_of_not_ge (hn k)
  exact hω.not_gt (by simpa only [Real.dist_eq] using hnear hv)

variable {p q : ℕ → ℕ} {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
local notation "J" n => Fin (p n) ⊕ Fin (q n)

/-- At a fixed exterior point with positive definite limiting Schur complement,
the trace of the inverse empirical Schur complement converges in probability. -/
theorem HasExteriorSchurLimit.inverse_trace {P : ∀ n, Measure (Ω n)}
    {Z : ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {U : ∀ n, Matrix (J n) (J n) ℝ}
    {e : ∀ n, Fin 2 ⊕ κ n ≃ J n} {x y t : ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : HasExteriorSchurLimit P Z U e x y t M) (hM : M.PosDef) :
    TendsToZeroInProbability P (fun n ω ↦
      ((signalSchurComplement (empiricalShiftedBlocks (Z n ω) x y t (U n) (e n)))⁻¹).trace -
      (M⁻¹).trace) :=
  inverse_trace_tendsToZero_of_entries P _ M hM.det_pos.ne' h.entries

end Papers.arxiv_2612_50207
