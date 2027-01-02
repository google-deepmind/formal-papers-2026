/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianEndpointTraceLimits

/-! # Signal Schur convergence at one from a fixed noise-root margin -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter MeasureTheory
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- A fixed positive noise-root margin at one allows the endpoint trace limits
to determine the empirical Schur complement of the two signal coordinates. -/
theorem PairedBulkRestoration.schur_limit_at_one_of_margin {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ}
    {ρ : ℝ} (B : PairedBulkRestoration P T ρ) (hρ : |ρ| ≤ 1) {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (c : Bool) {δ : ℝ} (hδ : 0 < δ)
    (hedge : Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y 1 δ (B.noise c n ω)})
      atTop (𝓝 0)) :
    let u := exteriorTracePair g k x y 1
    HasExteriorSchurLimit P (T c) B.rotation (fun n ↦ order (p n) (q n)) x y 1
      (schurFromTraces x y 1 ρ (dysonTraceMatrix 1 u.1 u.2)) := by
  let u := exteriorTracePair g k x y 1
  have hl : HasExteriorBulkLimits P (B.noise c) x y 1 δ (dysonTraceMatrix 1 u.1 u.2) := by
    refine ⟨hedge, ?_⟩
    intro i j ε hε
    have hall := B.trace_limits_at_one hg hk hx hy hp hq c hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hall (fun _ ↦ zero_le)
    intro n
    exact measure_mono (fun _ hw ↦ Or.inr ⟨i, j, hw.2⟩)
  exact B.schur_limit_of_bulk_limits hρ hg hk hx hy hp hq c hδ hl

end Papers.arxiv_2612_50207.SphericalDesign
