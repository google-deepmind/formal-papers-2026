/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.TracePairProbability
import Mathlib.Tactic

/-! # Passing an exterior projection bound to the noise edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology

/-- For a family of fits with a common leading root, first choose one fixed exterior
shift giving a sufficiently small limiting bound. Convergence of the root and inverse
trace at that shift then controls all the fits simultaneously, for either centering. -/
theorem projection_tail_of_exterior_bounds {Ω W : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (e : ℝ) (d : ℝ → ℝ) (s : Bool → ∀ n, Ω n → ℝ)
    (D : ℝ → Bool → ∀ n, Ω n → ℝ) (fit : Bool → ∀ n, Ω n → W n → Prop)
    (energy : ∀ n, W n → ℝ)
    (hsmall : ∀ ε > 0, ∃ t > e, (t-e) * d t < ε)
    (hs : ∀ c, TendsToZeroInProbability P (fun n ω ↦ s c n ω - e))
    (hD : ∀ t > e, ∀ c, TendsToZeroInProbability P (fun n ω ↦ D t c n ω - d t))
    (hbound : ∀ c n ω w, fit c n ω w → ∀ t, s c n ω < t →
      energy n w ≤ (t - s c n ω) * D t c n ω) :
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c w, fit c n ω w ∧ ε ≤ energy n w})
      atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨t, ht, hsmall'⟩ := hsmall ε hε
  let U : Set (ℝ × ℝ) := {z | z.1 < t ∧ (t - z.1) * z.2 < ε}
  have hU : IsOpen U := (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt ((continuous_const.sub continuous_fst).mul continuous_snd) continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU (e, d t) ⟨ht, hsmall'⟩
  let bad (c : Bool) n := {ω : Ω n | δ ≤ |s c n ω - e|} ∪
    {ω | δ ≤ |D t c n ω - d t|}
  have hone (c : Bool) : Tendsto (fun n ↦ P n (bad c n)) atTop (𝓝 0) := by
    have h := (hs c δ hδ).add (hD t ht c δ hδ)
    rw [zero_add] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ zero_le) (fun _ ↦ measure_union_le _ _)
  have htotal := (hone false).add (hone true)
  rw [zero_add] at htotal
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htotal (fun _ ↦ zero_le)
  intro n
  apply (measure_mono (t := bad false n ∪ bad true n) ?_).trans (measure_union_le _ _)
  rintro ω ⟨c, w, hw, hεw⟩
  have hb : ω ∈ bad c n := by
    by_contra hout
    change ¬(δ ≤ |s c n ω - e| ∨ δ ≤ |D t c n ω - d t|) at hout
    obtain ⟨hr, hd⟩ := not_or.mp hout
    have hdist : (s c n ω, D t c n ω) ∈ Metric.ball (e, d t) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨lt_of_not_ge hr, lt_of_not_ge hd⟩
    obtain ⟨hst, hprod⟩ := hball hdist
    exact hεw.not_gt ((hbound c n ω w hw t hst).trans_lt hprod)
  cases c
  · exact Or.inl hb
  · exact Or.inr hb

end Papers.arxiv_2612_50207
