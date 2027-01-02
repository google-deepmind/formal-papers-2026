/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EndpointNoiseMargin
public import Papers.arxiv_2612_50207.EndpointSchurTransfer
import Mathlib.Tactic

/-! # The Gaussian noise roots and the signal Schur complement at one -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- With probability tending to one, every noise root is at most one minus the
displayed positive margin. The same margin works for both centering conventions. -/
theorem PairedBulkRestoration.noise_margin_at_one {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ}
    {ρ : ℝ} (B : PairedBulkRestoration P T ρ) {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) :
    let M := gaussianDesignBound (2*(g+k+1)) 1
    let δ := min x y / (max x y + M^2)
    0 < δ ∧ ∀ c, Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y 1 δ (B.noise c n ω)})
      atTop (𝓝 0) := by
  intro M δ
  refine ⟨div_pos (lt_min hx hy) (add_pos_of_pos_of_nonneg
    (hx.trans_le (le_max_left x y)) (sq_nonneg M)), ?_⟩
  intro c
  have h := B.endpoint_design_bound_explicit hg hk hp hq c
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω hbad hgood
  exact hbad (bulkExterior_one_of_design_bound n (B.noise c n ω) hx hy hgood)

/-- At unit spectral parameter only a single scalar is needed for all four
entries of the limiting Schur complement. -/
theorem exteriorSchur_at_one {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (ρ : ℝ) :
    let z := exteriorTracePair g k x y 1
    let a := (1 + z.1 + z.2)⁻¹
    schurFromTraces x y 1 ρ (dysonTraceMatrix 1 z.1 z.2) =
      !![x+a, -(ρ*a); -(ρ*a), y+a] := by
  intro z a
  rw [(exteriorDysonTrace_one hg hk hx hy).2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schurFromTraces, signalPenalty, dysonCoefficient, smul_eq_mul, a, z]

/-- At one, the Gaussian model gives a common noise-root margin and the explicit
signal Schur limit. One restoration works for every fixed positive pair of ridge
penalties and for both known means and sample centering. -/
theorem gaussian_paired_schur_limit_at_one (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n)) :
    ∃ B : PairedBulkRestoration P (fun c n ↦ ccaAnalysisRows (R n) (μ n) c) ρ,
      ∀ {g k x y : ℝ}, 0 < g → 0 < k → 0 < x → 0 < y →
        Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g) →
        Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k) →
        let M := gaussianDesignBound (2*(g+k+1)) 1
        let δ := min x y / (max x y + M^2)
        let z := exteriorTracePair g k x y 1
        let a := (1 + z.1 + z.2)⁻¹
        0 < δ ∧ ∀ c,
          Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y 1 δ (B.noise c n ω)}) atTop (𝓝 0) ∧
          HasExteriorSchurLimit P (fun n ↦ ccaAnalysisRows (R n) (μ n) c) B.rotation
            (fun n ↦ order (p n) (q n)) x y 1 !![x+a, -(ρ*a); -(ρ*a), y+a] := by
  obtain ⟨B⟩ := gaussian_paired_bulk_restoration P R μ u v hu hv hρ hi hl
  refine ⟨B, ?_⟩
  intro g k x y hg hk hx hy hp hq
  obtain ⟨hδ, hnoise⟩ := B.noise_margin_at_one hg hk hx hy hp hq
  refine ⟨hδ, fun c ↦ ⟨hnoise c, ?_⟩⟩
  rw [← exteriorSchur_at_one hg hk hx hy ρ]
  exact B.schur_limit_at_one_of_margin hρ.le hg hk hx hy hp hq c hδ (hnoise c)

end Papers.arxiv_2612_50207.SphericalDesign
