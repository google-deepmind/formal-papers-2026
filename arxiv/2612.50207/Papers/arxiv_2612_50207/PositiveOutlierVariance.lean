/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ScoreCorrelationBounds
public import Papers.arxiv_2612_50207.Tuning
import Mathlib.Tactic

/-! # Positive limiting score variances in the informative regime -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory Filter Set
open scoped Topology

/-- If two fitted scores have a nonzero limiting covariance, convergence of their
covariance matrices implies that both limiting variances are strictly positive. -/
theorem variance_limits_pos_of_nonzero_covariance {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (V : ∀ n, Ω n → Matrix (Fin 2) (Fin 2) ℝ) (a b c : ℝ) (hc : c ≠ 0)
    (hV : ∀ n ω, (V n ω).PosSemidef)
    (htail : ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ i j, ε ≤
      |V n ω i j - (!![a,c;c,b] : Matrix (Fin 2) (Fin 2) ℝ) i j|}) atTop (𝓝 0)) :
    0 < a ∧ 0 < b := by
  let vec (M : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 2 × Fin 2) := M k.1 k.2
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a,c;c,b]
  let K : Set (Fin 2 × Fin 2 → ℝ) := {z | 0 ≤ z (0,0) ∧ 0 ≤ z (1,1) ∧
    0 ≤ z (0,0)*z (1,1) - z (0,1)*z (1,0)}
  have hdet : Continuous (fun z : Fin 2 × Fin 2 → ℝ ↦ z (0,0)*z (1,1) - z (0,1)*z (1,0)) := by
    fun_prop
  have closed : IsClosed K := (isClosed_le continuous_const (continuous_apply _)).inter
    ((isClosed_le continuous_const (continuous_apply _)).inter (isClosed_le continuous_const hdet))
  have hK : vec M ∈ K := by
    by_contra hout
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp closed.isOpen_compl (vec M) hout
    obtain ⟨n,hn⟩ := ((htail δ hδ).eventually_lt_const zero_lt_one).exists
    let bad := {ω : Ω n | ∃ i j, δ ≤ |V n ω i j - M i j|}
    change P n bad < 1 at hn
    obtain ⟨ω,hω⟩ : ∃ ω : Ω n, ω ∉ bad := by
      by_contra! hall
      rw [eq_univ_of_forall hall, measure_univ] at hn
      exact lt_irrefl _ hn
    have hd : dist (vec (V n ω)) (vec M) < δ := by
      rw [dist_eq_norm, pi_norm_lt_iff hδ]
      exact fun k ↦ lt_of_not_ge fun hk ↦ hω ⟨k.1,k.2,hk⟩
    exact (hball (Metric.mem_ball.mpr hd)) ⟨(hV n ω).diag_nonneg,(hV n ω).diag_nonneg,
      by simpa only [Matrix.det_fin_two,vec] using (hV n ω).det_nonneg⟩
  obtain ⟨ha,hb,hd⟩ : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ a*b-c*c := hK
  have hprod : 0 < a*b := (mul_self_pos.mpr hc).trans_le (sub_nonneg.mp hd)
  exact (mul_pos_iff.mp hprod).resolve_right (fun h ↦ ha.not_gt h.1)

end Papers.arxiv_2612_50207
