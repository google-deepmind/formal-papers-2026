/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CutoffSmoothedTrace
public import Papers.arxiv_2612_50207.SphericalBulkExterior
public import Papers.arxiv_2612_50207.StrongSignalSeparation
import Mathlib.Tactic

/-! # The fixed-cutoff trace of the two centered data matrices in Lemma C.3 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix MeasureTheory SphericalDesign
open scoped Topology Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- On paired rows with proportional dimensions, the signed fixed-cutoff traces for
known means and sample centering converge jointly. The random levels may differ for
the two fits. Their convergence in probability to t₀ suffices even when t₀=e. -/
theorem paired_cutoffSmoothedRidgeTrace_tendsTo {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n)))
    (T : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (q n)))
    {γx γy : ℝ} (hp : Tendsto (fun n ↦ (p n:ℝ)/n) atTop (𝓝 γx))
    (hq : Tendsto (fun n ↦ (q n:ℝ)/n) atTop (𝓝 γy))
    (x y : ℕ → ℝ) (hpen : ∀ᶠ n in atTop, 0 < x n ∧ 0 < y n)
    (μ : Bool → VectorMeasure ℝ Two) [∀ c, IsFiniteMeasure (μ c).variation]
    {e t₀ τ : ℝ} (he : e ≤ t₀) (hτ : 0 < τ) {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (t : Bool → ∀ n, Ω n → ℝ) (ht : ∀ c, TendsToZeroInProbability P (fun n ω ↦ t c n ω-t₀)) :
    let S := fun c n (ω : Ω n) ↦ bulkGram n
      (fromCols (ccaAnalysisRows (R n) 0 c ω) (ccaAnalysisRows (T n) 0 c ω))
    (∀ c, HasRidgeMatrixWeakLimit P (S c) x y (μ c)) →
    let χ := fixedEdgeCutoff e τ
    let L := fun c ↦ -(∫ᵛ z, χ z * (t₀-z)⁻¹ ∂•(μ c))
    let G := fun c n (ω : Ω n) ↦ cutoffSmoothedRidgeTrace n (S c n ω) (x n) (y n) χ (η n) (t c n ω)
    (∀ c, (μ c).Integrable (fun z ↦ χ z * (t₀-z)⁻¹)) ∧
      ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c, δ ≤ ‖G c n ω-L c‖}) atTop (𝓝 0) := by
  intro S hweak χ L G
  let M := max (γx+γy) 0 + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hdim : Tendsto (fun n : ℕ ↦ ((p n+q n:ℕ):ℝ)/n) atTop (𝓝 (γx+γy)) := by
    simpa only [Nat.cast_add, add_div] using hp.add hq
  have hcap : ∀ᶠ n : ℕ in atTop, ((p n+q n:ℕ):ℝ)/n ≤ M :=
    (hdim.eventually_lt_const ((le_max_left _ _).trans_lt (lt_add_one _))).mono fun _ h ↦ h.le
  have hS (c : Bool) (n : ℕ) (ω : Ω n) : (S c n ω).PosSemidef := by
    let W := fromCols (ccaAnalysisRows (R n) 0 c ω) (ccaAnalysisRows (T n) 0 c ω)
    change (bulkGram n W).PosSemidef
    simpa only [bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self W).smul (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n:ℝ)⁻¹)
  have spec := fixedEdgeCutoff_spec e hτ
  have one (c : Bool) := cutoffSmoothedRidgeTrace_tendsTo P (S c) x y (μ c) (hweak c)
    hM hcap (.of_forall (hS c)) hpen hτ he χ spec.1 spec.2.2 hη (t c) (ht c)
  refine ⟨fun c ↦ (one c).1, ?_⟩
  intro δ hδ
  let bad := fun c n ↦ {ω : Ω n | δ ≤ ‖G c n ω-L c‖}
  have hbad (c : Bool) : Tendsto (fun n ↦ P n (bad c n)) atTop (𝓝 0) := by
    simpa only [bad, G, L, abs_of_nonneg (norm_nonneg _)] using (one c).2 δ hδ
  have hsum := (hbad false).add (hbad true)
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  apply (measure_mono (t := bad false n ∪ bad true n) ?_).trans (measure_union_le _ _)
  rintro ω ⟨c,hc⟩
  cases c
  · exact Or.inl hc
  · exact Or.inr hc

end Papers.arxiv_2612_50207
