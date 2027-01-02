/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SignalSchurNormLimit
import Mathlib.Tactic

/-! # Identifying a matrix limit from an identity on events of probability tending to one -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- An identity between two random matrices identifies their limits when it holds on
events of probability tending to one. The scalar argument of the identity may also vary. -/
theorem schurLimit_eq_of_event_identity {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (A M : ∀ n, Ω n → Two) (F G : Two) (r : ℕ → ℝ) (φ : ℝ × Two → Two)
    (hc : ContinuousAt φ (1,G)) (hr : Tendsto r atTop (𝓝 1))
    (hA : TendsToZeroInProbability P (fun n ω ↦ ‖A n ω - F‖))
    (hM : TendsToZeroInProbability P (fun n ω ↦ ‖M n ω - G‖))
    (V : ∀ n, Set (Ω n)) (hV : Tendsto (fun n ↦ P n (V n)ᶜ) atTop (𝓝 0))
    (hid : ∀ᶠ n in atTop, ∀ ω ∈ V n, A n ω = φ (r n,M n ω)) :
    F = φ (1,G) := by
  by_contra h
  let ε := dist F (φ (1,G))/3
  have hε : 0 < ε := div_pos (dist_pos.mpr h) (by norm_num)
  obtain ⟨δ,hδ,hφ⟩ := Metric.continuousAt_iff.mp hc ε hε
  let B := fun n ↦ {ω : Ω n | ε ≤ |‖A n ω-F‖|}
  let C := fun n ↦ {ω : Ω n | δ ≤ |‖M n ω-G‖|}
  have hsmall : Tendsto (fun n ↦ P n (B n) + P n (C n) + P n (V n)ᶜ) atTop (𝓝 0) := by
    simpa only [zero_add] using (((hA ε hε).add (hM δ hδ)).add hV)
  obtain ⟨n,hn,hrn,hi⟩ := ((hsmall.eventually_lt_const (zero_lt_one : (0:ℝ≥0∞)<1)).and
    ((Metric.tendsto_nhds.mp hr δ hδ).and hid)).exists
  have hcov : (univ : Set (Ω n)) ⊆ (B n ∪ C n) ∪ (V n)ᶜ := by
    intro ω _
    by_cases hb : ω ∈ B n
    · exact Or.inl (Or.inl hb)
    by_cases hc : ω ∈ C n
    · exact Or.inl (Or.inr hc)
    by_cases hv : ω ∈ V n
    · have hb' : dist F (A n ω) < ε := by
        rw [dist_comm,dist_eq_norm]
        simpa only [B,mem_ofPred_eq,abs_of_nonneg (norm_nonneg _),not_le] using hb
      have hc' : dist (M n ω) G < δ := by
        rw [dist_eq_norm]
        simpa only [C,mem_ofPred_eq,abs_of_nonneg (norm_nonneg _),not_le] using hc
      have hd := hφ (show dist (r n,M n ω) (1,G) < δ by
        rw [Prod.dist_eq,max_lt_iff]; exact ⟨hrn,hc'⟩)
      have ht := dist_triangle F (A n ω) (φ (1,G))
      rw [← hi ω hv] at hd
      exfalso
      dsimp only [ε] at hb' hd
      linarith only [hb',hd,ht,(show 0 ≤ dist F (φ (1,G)) from dist_nonneg)]
    · exact Or.inr hv
  have hu := (measure_mono (μ := P n) hcov).trans ((measure_union_le ..).trans
    (add_le_add (measure_union_le ..) le_rfl))
  rw [measure_univ] at hu
  exact (not_lt_of_ge hu) hn

end Papers.arxiv_2612_50207.SphericalDesign
