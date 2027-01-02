/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.NormalizedTraceBounds
public import Papers.arxiv_2612_50207.ExpectedTraceCompact
public import Papers.arxiv_2612_50207.ExpectedTraceIdentification
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! # Uniform operator norm control from the four weighted trace entries -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The four entry limits imply convergence in Euclidean operator norm. -/
theorem traceMatrix_tendsto_of_entries (A : ℕ → Two) (B : Two)
    (h : ∀ i j, Tendsto (fun n ↦ A n i j) atTop (𝓝 (B i j))) :
    Tendsto A atTop (𝓝 B) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he (i j : Fin 2) : ∀ᶠ n in atTop, dist (A n i j) (B i j) < ε/3 :=
    Metric.tendsto_nhds.mp (h i j) _ (by positivity)
  have hall := Filter.eventually_all.mpr (fun i ↦ Filter.eventually_all.mpr (he i))
  filter_upwards [hall] with n hn
  rw [dist_eq_norm]
  exact (two_opNorm_le_of_entries _ (by positivity : 0 ≤ ε/3)
    (fun i j ↦ (hn i j).le)).trans_lt (by linarith)

/-- A uniform deterministic bound on the means and uniform centered entry tails
give a joint operator norm tail over all penalties and both centering conventions. -/
theorem uniformTraceTail_of_centered_entries {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) {Z : Type*} (K : Set Z)
    (G : ∀ n, Bool → Z → Ω n → Two) (E : ℕ → Bool → Z → Two) (L : Z → Two)
    (hmean : ∀ ε > 0, ∀ᶠ n in atTop, ∀ c z, z ∈ K → ‖E n c z - L z‖ < ε)
    (hcen : ∀ c i j, ∀ δ > 0, Tendsto (fun n ↦ P n
      {ω | ∃ z ∈ K, δ ≤ |G n c z ω i j - E n c z i j|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ε ≤ ‖G n c z ω - L z‖})
      atTop (𝓝 0) := by
  classical
  intro ε hε
  let δ := ε/6
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let bad (k : Bool × Fin 2 × Fin 2) n := {ω : Ω n | ∃ z ∈ K,
    δ ≤ |G n k.1 z ω k.2.1 k.2.2 - E n k.1 z k.2.1 k.2.2|}
  have total : Tendsto (fun n ↦ ∑ k, P n (bad k n)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun (k : Bool × Fin 2 × Fin 2) _ ↦ hcen k.1 k.2.1 k.2.2 δ hδ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds total
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hmean (ε/2) (half_pos hε)] with n hn
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le (P n) (fun k ↦ bad k n))
  rintro ω ⟨c,z,hz,hω⟩
  by_contra hbad
  have entry (i j : Fin 2) : |G n c z ω i j - E n c z i j| ≤ δ := by
    apply le_of_not_ge
    intro hi
    exact hbad (mem_iUnion.mpr ⟨(c,i,j),z,hz,hi⟩)
  have hbound := two_opNorm_le_of_entries (G n c z ω - E n c z) hδ.le entry
  have htriangle := dist_triangle (G n c z ω) (E n c z) (L z)
  simp only [dist_eq_norm] at htriangle
  have hm := hn c z hz
  dsimp [δ] at hbound
  linarith

/-- Concentration about the entrywise expectations identifies their limit along
every convergent parameter sequence. Compactness gives uniform convergence of
these expectations, and the same concentration bound controls the observed matrices. -/
theorem uniformTrace_of_convergent_sequences {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {Z : Type*} [PseudoMetricSpace Z] (K : Set Z) (hK : IsCompact K)
    (G : ∀ n, Bool → Z → Ω n → Two) (L : Z → Two) :
    let E : ℕ → Bool → Z → Two := fun n c z ↦ Matrix.of fun i j ↦ ∫ ω, G n c z ω i j ∂P n
    (∀ (z : ℕ → Z), (∀ n, z n ∈ K) → ∀ z₀ ∈ K, Tendsto z atTop (𝓝 z₀) →
      ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c, δ ≤ ‖G n c (z n) ω - L z₀‖}) atTop (𝓝 0)) →
    (∀ c i j, ∀ δ > 0, Tendsto (fun n ↦ P n
      {ω | ∃ z ∈ K, δ ≤ |G n c z ω i j - E n c z i j|}) atTop (𝓝 0)) →
    ContinuousOn L K ∧
      (∀ δ > 0, ∀ᶠ n in atTop, ∀ c z, z ∈ K → ‖E n c z - L z‖ < δ) ∧
      ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ δ ≤ ‖G n c z ω - L z‖})
        atTop (𝓝 0) := by
  intro E hseq hcenter
  have along (c : Bool) (z : ℕ → Z) (hz : ∀ n, z n ∈ K) (z₀ : Z)
      (hz₀ : z₀ ∈ K) (hzlim : Tendsto z atTop (𝓝 z₀)) :
      Tendsto (fun n ↦ E n c (z n)) atTop (𝓝 (L z₀)) := by
    apply traceMatrix_tendsto_of_entries
    intro i j
    apply expectedMatrixEntry_tendsto_of_tails P (fun c n ω ↦ G n c (z n) ω) (L z₀)
      (hseq z hz z₀ hz₀ hzlim) c i j
    intro δ hδ
    apply (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) _)).mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcenter c i j δ hδ)
      (fun _ ↦ zero_le)
    exact fun n ↦ measure_mono fun ω hω ↦ ⟨z n, hz n, hω⟩
  have compact (c : Bool) := compact_uniform_of_sequential K hK (fun n z ↦ E n c z) L (along c)
  have means (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ c z, z ∈ K → ‖E n c z - L z‖ < δ := by
    apply Filter.eventually_all.mpr
    intro c
    simpa only [dist_eq_norm] using (compact c).2 δ hδ
  exact ⟨(compact false).1, means, uniformTraceTail_of_centered_entries P K G E L means hcenter⟩

end Papers.arxiv_2612_50207
