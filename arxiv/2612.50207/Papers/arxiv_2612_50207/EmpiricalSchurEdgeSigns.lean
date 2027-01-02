/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteShiftedEdgeSigns
public import Papers.arxiv_2612_50207.UniformEmpiricalSchurRegularity
public import Papers.arxiv_2612_50207.HatSpectralEdgeProbability
public import Papers.arxiv_2612_50207.WeakBulkScalarCompact
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Values of the conditional Schur edge at fixed offsets on the fluctuation scale -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

/-- At either sign of a fixed multiple of the edge scale, the shifted edge has that
sign and its magnitude lies between deterministic multiples of the offset. The
same constants work for every fixed multiple and for both centering conventions. -/
theorem ridgeHatConditionalEdge_signed_offsets {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    {N q : ℕ → ℕ} (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop)
    (R : ∀ n, Fin (N n) → Ω n → EuclideanSpace ℝ (Fin (q n)))
    (m : ∀ n, EuclideanSpace ℝ (Fin (q n))) (y : ℕ → ℝ) (hy : ∀ n, 0 < y n)
    {γy y₀ : ℝ} (hγy : 0 < γy) (hy₀ : 0 < y₀) (hyLim : Tendsto y atTop (𝓝 y₀))
    (p : ℕ → ℕ) (hp : ∀ᶠ n in atTop, 0 < p n) (x : ℕ → ℝ) {γx x₀ : ℝ}
    (hγx : 0 < γx) (hγ : Tendsto (fun n ↦ (p n : ℝ)/N n) atTop (𝓝 γx))
    (hx₀ : 0 < x₀) (hx : Tendsto x atTop (𝓝 x₀)) :
    let Y := fun (c : Bool) n (ω : Ω n) ↦ ccaAnalysisRows (R n) (m n) c ω
    let h := fun c n (ω : Ω n) ↦ ridgeHatSpectrum (hn n) (y n) (hy n) (Y c n ω)
    let E := fun c n (ω : Ω n) ↦ ridgeHatConditionalEdge (p n) (hn n) (x n) (y n) (hy n) (Y c n ω)
    let L := fun c n (ω : Ω n) ↦ finiteShiftedEdge (p n) (x n) (h c n ω)
    (∀ c, TendsToZeroInProbability P (fun n ω ↦
      (⨆ j, rowGramSpectrum (N n) (Y c n ω) j) - (1+Real.sqrt γy)^2)) →
    (∀ c (f : ℝ →ᵇ ℝ), TendsToZeroInProbability P (fun n ω ↦
      (N n : ℝ)⁻¹ * ∑ j, f (rowGramSpectrum (N n) (Y c n ω) j) -
        ∫ s, f s ∂(companionMarchenkoPastur γy))) →
    ∃ b > (0 : ℝ), ∃ B > (0 : ℝ), ∀ M > (0 : ℝ),
      let d := fun n ↦ M * (N n : ℝ) ^ (-(2/3 : ℝ))
      Tendsto (fun n ↦ P n {ω | ¬ ∀ c, 0 < E c n ω - d n ∧
        L c n ω (E c n ω + d n) ∈ Icc (b * d n) (B * d n) ∧
        -(L c n ω (E c n ω - d n)) ∈ Icc (b * d n) (B * d n)}) atTop (𝓝 0) := by
  intro Y h E L hmax hweak
  obtain ⟨r, hr, b, hb, B, hB, hreg⟩ := ridgeHatConditionalEdge_uniform_regularity
    P hn R m y hy hγy hy₀ hyLim p hp x hγx hγ hx₀ hx hmax hweak
  refine ⟨b, hb, B, hB, ?_⟩
  intro M hM d
  have hscale : Tendsto (fun n ↦ (N n : ℝ) ^ (-(2/3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (2/3 : ℝ))).comp
      (tendsto_natCast_atTop_atTop.comp hN)
  have hd : Tendsto d atTop (𝓝 0) := by simpa only [d, mul_zero] using hscale.const_mul M
  let F := asymptoticEventFilter P
  have hI := eventFilter_tendsto_sampleIndex P
  have hgood : ∀ᶠ a : Σ n, Ω n in F, ∀ c (t : ℝ), |t - E c a.1 a.2| ≤ r →
      SchurEdgeRegularAt (p a.1) (x a.1) (h c a.1 a.2) b B t := hreg
  change ∀ᶠ a : Σ n, Ω n in F, ∀ c, 0 < E c a.1 a.2 - d a.1 ∧
    L c a.1 a.2 (E c a.1 a.2 + d a.1) ∈ Icc (b * d a.1) (B * d a.1) ∧
    -(L c a.1 a.2 (E c a.1 a.2 - d a.1)) ∈ Icc (b * d a.1) (B * d a.1)
  filter_upwards [hgood, hI.eventually hp, hI.eventually (hx.eventually_const_lt hx₀),
    hI.eventually (hd.eventually_lt_const hr)] with a ha hpa hxa hda
  intro c
  have hdpos : 0 < d a.1 := mul_pos hM (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hn a.1)) _)
  have hleft : |(E c a.1 a.2 - d a.1) - E c a.1 a.2| ≤ r := by
    rw [show (E c a.1 a.2 - d a.1) - E c a.1 a.2 = -d a.1 by ring, abs_neg, abs_of_pos hdpos]
    exact hda.le
  refine ⟨(ha c _ hleft).1.1, ?_⟩
  exact finiteShiftedEdge_signed_sandwich (hn a.1) hpa hxa (h c a.1 a.2)
    (ridgeHatSpectrum_nonneg (hn a.1) (y a.1) (hy a.1) (Y c a.1 a.2))
    (ha c) hdpos hda.le

end Papers.arxiv_2612_50207
