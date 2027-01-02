/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorSchurForms
public import Papers.arxiv_2612_50207.SphericalExteriorLimit
import Mathlib.Tactic

/-! # The posterior bulk bound in the independent noise coordinates -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix MeasureTheory Filter
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {p q : ℕ → ℕ}
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- The posterior bulk and coupling event of the eigengap theorem supplies a fixed
lower bound on the independent noise pencil, for either centering convention. -/
theorem PairedBulkRestoration.posterior_bulk_gap_transfer {P : ∀ n, Measure (Ω n)}
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ b C : ℝ}
    (B : PairedBulkRestoration P T ρ) (c : Bool) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hb : 0 < b) :
    let K := fun n ω ↦ sphericalPosteriorSignalBlocks n (p n) (q n) ρ
      (fun k ↦ WithLp.toLp 2 (T c n ω k)) (B.rotation n)
    let x := fun n ↦ oracleRidgePenalty (((p n+1 : ℕ) : ℝ)/n) ρ
    let y := fun n ↦ oracleRidgePenalty (((q n+1 : ℕ) : ℝ)/n) ρ
    Tendsto (fun n ↦ P n {ω | b • 1 ≤ (K n ω).toBlocks₂₂ ∧ ‖(K n ω).toBlocks₁₂‖ ≤ C}ᶜ)
      atTop (𝓝 0) →
    ∃ b' > (0 : ℝ), Tendsto (fun n ↦ P n
      {ω | ¬ b' • 1 ≤ bulkShiftedPencil n (B.noise c n ω) (x n) (y n) ρ}) atTop (𝓝 0) := by
  intro K x y hgood
  have hd : 0 < 1-ρ^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))
  let a := ρ / (1-ρ^2)
  have ha : 0 < a := div_pos hρ hd
  refine ⟨a⁻¹*b, mul_pos (inv_pos.mpr ha) hb, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgood
    (Eventually.of_forall (fun _ ↦ zero_le))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨H, hH⟩ := B.restore c n hn
  apply measure_mono
  intro ω hbad hok
  apply hbad
  have hs : (K n ω).toBlocks₂₂ = a • bulkShiftedPencil n (B.noise c n ω) (x n) (y n) ρ := by
    rw [← hH]
    exact H.posterior_bulk_eq_scaled_shifted hρ.ne' hd.ne' ω
  have hlo : b • 1 ≤ (K n ω).toBlocks₂₂ := hok.1
  rw [hs] at hlo
  simpa only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using
    smul_le_smul_of_nonneg_left hlo (inv_nonneg.mpr ha.le)

end Papers.arxiv_2612_50207.SphericalDesign
