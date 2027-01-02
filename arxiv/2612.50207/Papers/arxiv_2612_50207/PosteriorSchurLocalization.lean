/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EndpointTraceTransfer
public import Papers.arxiv_2612_50207.BulkRowInverse
import Mathlib.Tactic

/-! # Localization of the four Gaussian forms by the lower bound on the bulk -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter MeasureTheory Set
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

/-- A bound for the scaled design and the inverse bulk pencil bounds each effective
block, including the off-diagonal blocks. The penalties may depend on the sample size. -/
theorem effectiveBlock_bound_of_inverse {p q m : ℕ} (n : ℕ)
    (W : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) (x y t : ℝ) {D V : ℝ}
    (hd : (Real.sqrt n)⁻¹ * ‖W‖ ≤ D) (hi : ‖(bulkShiftedPencil n W x y t)⁻¹‖ ≤ V)
    (i j : Fin 2) :
    ‖effectiveBlock n x y t i j W‖ ≤ (|t|+1) + (|t|+1)*D*V*D*(|t|+1) := by
  let E := observationForm m t
  let Z := viewDesign n W
  let H := t • penalty p q x y + Zᵀ*E*Z
  have hH : bulkShiftedPencil n W x y t = H := pencil_design n W x y t
  rw [hH] at hi
  have hE := observationForm_norm_le m t
  have hZ := (viewDesign_norm_le n W).trans hd
  have hD := (norm_nonneg _).trans hZ
  have hV := (norm_nonneg _).trans hi
  change ‖_ * (E - E*Z*H⁻¹*Zᵀ*E) * _‖ ≤ _
  apply (spherical_effective_block_norm _ i j).trans
  apply (effective_kernel_norm_le E Z H).trans
  change ‖observationForm m t‖ + ‖observationForm m t‖ * ‖viewDesign n W‖ * ‖H⁻¹‖ *
    ‖viewDesign n W‖ * ‖observationForm m t‖ ≤ _
  gcongr

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "K" n => Fin (p n) ⊕ Fin (q n)
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- A positive bulk lower bound with probability tending to one supplies a common
measurable event on which all four effective kernels have bounded operator norm. -/
theorem PairedBulkRestoration.effective_blocks_on_bulk_gap
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (c : Bool) (x y : ℕ → ℝ) (t : ℝ) {b : ℝ} (hb : 0 < b)
    (hbulk : Tendsto (fun n ↦ P n {ω | b • 1 ≤
      bulkShiftedPencil n (B.noise c n ω) (x n) (y n) t}ᶜ) atTop (𝓝 0)) :
    ∃ (C : ℝ) (G : ∀ n, Set (Matrix (Fin (bulkRowCount c n)) (K n) ℝ)),
      (∀ n, MeasurableSet (G n)) ∧
      (∀ n w, w ∈ G n → ∀ i j, ‖effectiveBlock n (x n) (y n) t i j w‖ ≤ C) ∧
      Tendsto (fun n ↦ P n {ω | B.noise c n ω ∉ G n}) atTop (𝓝 0) := by
  obtain ⟨D, _, hD⟩ := B.endpoint_design_bound hg hk hp hq c
  let G n : Set (Matrix (Fin (bulkRowCount c n)) (K n) ℝ) := {w |
    (Real.sqrt n)⁻¹ * ‖w‖ ≤ D ∧ ‖(bulkShiftedPencil n w (x n) (y n) t)⁻¹‖ ≤ 1/b}
  refine ⟨_, G, ?_, fun n w hw i j ↦ effectiveBlock_bound_of_inverse n w _ _ _ hw.1 hw.2 i j, ?_⟩
  · intro n
    exact (measurableSet_le (measurable_const.mul measurable_norm) measurable_const).inter
      (measurableSet_le ((measurable_bulkShiftedPencil_inv _ _ _ n (x n) (y n) t).norm)
        measurable_const)
  · have h := hD.add hbulk
    rw [zero_add] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    intro n
    refine (measure_mono (t := {ω | (Real.sqrt n)⁻¹ * ‖B.noise c n ω‖ ≤ D}ᶜ ∪
      {ω | b • 1 ≤ bulkShiftedPencil n (B.noise c n ω) (x n) (y n) t}ᶜ) ?_).trans
      (measure_union_le _ _)
    intro ω hbad
    by_cases hd : (Real.sqrt n)⁻¹ * ‖B.noise c n ω‖ ≤ D
    · right
      intro hpos
      exact hbad ⟨hd, (posDef_and_inverse_norm_of_lower_bound _ hb hpos).2⟩
    · exact Or.inl hd

end Papers.arxiv_2612_50207.SphericalDesign
