/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkTraceCompactStability
public import Papers.arxiv_2612_50207.Tuning
import Mathlib.Tactic

/-! # Convergence of the trace matrix evaluated at estimated marginal traces -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter MeasureTheory Matrix
open scoped Topology

/-- Each entry of the Dyson trace matrix is continuous wherever its rational denominator
is nonzero. -/
theorem dysonTraceMatrix_entry_continuousAt {t : ℝ} {z₀ : ℝ × ℝ}
    (hD : dysonDenom t z₀.1 z₀.2 ≠ 0) (i j : Fin 2) :
    ContinuousAt (fun z : ℝ × ℝ ↦ dysonTraceMatrix t z.1 z.2 i j) z₀ := by
  let D (z : ℝ × ℝ) := dysonDenom t z.1 z.2
  let F (z : ℝ × ℝ) :=
    !![(t+(t^2-1)*z.2)/D z, -1/D z; -1/D z, (t+(t^2-1)*z.1)/D z]
  have hd : ContinuousAt D z₀ := by unfold D dysonDenom; fun_prop
  have h : ContinuousAt (fun z ↦ F z i j) z₀ := by
    fin_cases i <;> fin_cases j
    · change ContinuousAt (fun z : ℝ × ℝ ↦ (t+(t^2-1)*z.2)/D z) z₀
      fun_prop (disch := exact hD)
    · exact continuousAt_const.div hd hD
    · exact continuousAt_const.div hd hD
    · change ContinuousAt (fun z : ℝ × ℝ ↦ (t+(t^2-1)*z.1)/D z) z₀
      fun_prop (disch := exact hD)
  apply h.congr
  filter_upwards [hd.eventually_ne (show D z₀ ≠ 0 from hD)] with z hz
  exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i j) (dysonTraceMatrix_entries hz).symm

/-- Convergence of the two marginal traces and of the ratio of rows to divisor implies
convergence of every entry of the scaled Dyson trace matrix at a fixed exterior level. -/
theorem dysonTraceMatrix_entry_tendsto_exterior {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (z : ∀ n, Ω n → ℝ × ℝ) {m : ℕ → ℕ} {g k x y t : ℝ}
    (hpairs : TendsToZeroInProbability P (fun n ω ↦ dist (z n ω) (exteriorTracePair g k x y t)))
    (hm : Tendsto (fun n ↦ (m n : ℝ)/n) atTop (𝓝 1))
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (ht : 1 < t) (i j : Fin 2) :
    TendsToZeroInProbability P (fun n ω ↦ ((m n : ℝ)/n) * dysonTraceMatrix t (z n ω).1 (z n ω).2 i j
      - dysonTraceMatrix t (exteriorTracePair g k x y t).1 (exteriorTracePair g k x y t).2 i j) := by
  let z₀ := exteriorTracePair g k x y t
  have hroot := (bulkDyson_above_one_iff (p := (x,y)) (u := z₀.1) (v := z₀.2)
    hg hk hx hy ht).mpr ⟨rfl, rfl⟩
  have hD : dysonDenom t z₀.1 z₀.2 ≠ 0 := by
    have hu := hroot.1
    have hv := hroot.2.1
    have ht' := zero_lt_one.trans ht
    have hsq : 0 < t^2-1 := by nlinarith only [ht, sq_nonneg (t-1)]
    unfold dysonDenom
    positivity
  let F (z : ℝ × ℝ) := dysonTraceMatrix t z.1 z.2 i j
  let f (w : ℝ × (ℝ × ℝ)) := w.1 * F w.2
  have hF : ContinuousAt F z₀ := dysonTraceMatrix_entry_continuousAt (z₀ := z₀) hD i j
  have hsnd : ContinuousAt (fun w : ℝ × (ℝ × ℝ) ↦ w.2) (1, z₀) := continuousAt_snd
  have hc : ContinuousAt f (1, z₀) := continuousAt_fst.mul (hF.comp_of_eq hsnd rfl)
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp hc ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hpairs δ hδ)
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Metric.tendsto_nhds.mp hm δ hδ] with n hn
  apply measure_mono
  intro ω hbad
  change δ ≤ |dist (z n ω) z₀|
  rw [abs_of_nonneg dist_nonneg]
  by_contra! hnear
  have hdist : dist (((m n : ℝ)/n), z n ω) (1, z₀) < δ := max_lt hn hnear
  have h := hsmall hdist
  change ε ≤ |((m n : ℝ)/n) * F (z n ω) - F z₀| at hbad
  change |((m n : ℝ)/n) * F (z n ω) - 1 * F z₀| < ε at h
  rw [one_mul] at h
  exact hbad.not_gt h

end Papers.arxiv_2612_50207.SphericalDesign
