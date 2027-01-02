/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EmpiricalEdgeMass
public import Papers.arxiv_2612_50207.WeakEdgeMass
import Mathlib.Tactic

/-! # Passing the ridge trace count to the limiting measure in Lemma C.3 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix MeasureTheory Set SphericalDesign
open scoped Topology BoundedContinuousFunction

/-- Integral of a test function against the trace of the empirical weighted spectral
measure. Each ordered root carries its score covariance trace divided by n. -/
noncomputable def ridgeEdgeTraceTest {p q : ℕ} (n : ℕ)
    (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (x y : ℝ) (f : ℝ →ᵇ ℝ) : ℝ :=
  (n:ℝ)⁻¹ * ∑ i,
    (edgeModeWeight S (selectedRidgeDirection x y i S)).trace * f (selectedRidgeRoot x y i S)

/-- At a fixed radius, a bounded continuous cutoff transfers the empirical trace count
to a closed interval of the limiting measure. The error in the unnormalized count
is of order n^ε with ε<1. -/
theorem limitingRidgeTrace_edgeMass_of_localCount {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (S : ∀ n, Ω n → Matrix (Fin (p n) ⊕ Fin (q n)) (Fin (p n) ⊕ Fin (q n)) ℝ)
    (x y : ℕ → ℝ) (dim : ∀ n, 0 < Fintype.card (Fin (p n) ⊕ Fin (q n)))
    (μ : Measure ℝ) [IsFiniteMeasure μ] {e K r η R₀ ε : ℝ} (hr : 0 < r)
    (hη : 0 < η) (hηr : η ≤ r) (houter : 8*r ≤ R₀) (hK : 0 ≤ K) (hε : ε < 1)
    (G : ∀ n, Set (Ω n)) (hG : Tendsto (fun n ↦ (P n).real (G n)ᶜ) atTop (𝓝 0))
    (hmodel : ∀ᶠ n in atTop, ∀ ω ∈ G n, (S n ω).PosSemidef ∧ 0 < x n ∧ 0 < y n ∧
      let roots := fun i ↦ selectedRidgeRoot (x n) (y n) i (S n ω)
      |roots ⟨0,dim n⟩-e| ≤ r ∧ HasLocalEdgeCount n roots (roots ⟨0,dim n⟩) η R₀ 2 K ((n:ℝ)^ε))
    (hweak : ∀ f : ℝ →ᵇ ℝ, TendsToZeroInProbability P
      (fun n ω ↦ ridgeEdgeTraceTest n (S n ω) (x n) (y n) f - ∫ z, f z ∂μ)) :
    μ.real (Icc (e-r) e) ≤ (64*K)*(r*Real.sqrt r) := by
  apply edgeMass_le_of_weakTestLimits P μ (fun n ω ↦ ridgeEdgeTraceTest n (S n ω) (x n) (y n))
    (e := e) hr hweak
  intro f hf hoff δ hδ
  have hrem : Tendsto (fun n : ℕ ↦ (n:ℝ)^(ε-1)) atTop (𝓝 0) := by
    simpa only [neg_sub, Function.comp_def] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hε)).comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
    (.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hmodel, eventually_gt_atTop (0:ℕ), hrem.eventually_lt_const hδ] with n hn hn₀ hd
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hbad hω
  obtain ⟨hS, hx, hy, hnear, hc⟩ := hn ω hω
  obtain ⟨F, hroots, hdirs⟩ := selectedRidgeBasis_spec (S n ω) hS hx hy
  have he := empiricalEdgeMass_le_of_selectedLocalEdgeCount n (S n ω) (x n) (y n) (dim n)
    hn₀ hS hx hy hη hηr hr houter hK hc hnear f hf (fun z hz ↦ hoff z hz.le) F
  simp only [hroots, hdirs] at he
  exact (not_lt_of_ge (he.trans (add_le_add le_rfl hd.le))) hbad

end Papers.arxiv_2612_50207
