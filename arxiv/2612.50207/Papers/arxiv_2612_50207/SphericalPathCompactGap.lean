/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalPathSeparation
import Mathlib.Tactic

/-! # Uniform spectral separation from positive pointwise gaps

On a compact set of positive penalties, the sample roots have a common
deterministic Lipschitz bound. A lower bound for the gap at one penalty
therefore persists in a neighborhood whose radius depends on that bound.
A finite subcover suffices even when the pointwise bounds vary discontinuously.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix Set Filter MeasureTheory
open scoped Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {p q : ℕ → ℕ}
local notation "J" n => Fin (p n) ⊕ Fin (q n)

/-- If at every penalty the two fits have a positive gap with probability
tending to one, a single positive gap holds on the whole compact penalty set
for both fits with probability tending to one. -/
theorem compact_separation_of_local_gap (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (D : ∀ n, Bool → Ω n → Matrix (Fin n) (J n) ℝ)
    (dim : ∀ n, 2 ≤ Fintype.card (J n)) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (hne : K.Nonempty) {ℓ : ℝ} (hℓ : 0 < ℓ) (hp : ∀ z ∈ K, ℓ ≤ z.1 ∧ ℓ ≤ z.2)
    (hlocal : ∀ z ∈ K, ∃ a > (0 : ℝ), ∀ c : Bool, Tendsto (fun n ↦ (P n).real
      {ω | leadingRidgeGap (dim n) z.1 z.2 (empiricalGram (D n c ω)) < a}) atTop (𝓝 0)) :
    ∃ g : ℝ, 0 < g ∧ Tendsto (fun n ↦ (P n).real {ω | ∀ c : Bool,
      uniformRidgeSeparation (D n c ω) (dim n) K g}) atTop (𝓝 1) := by
  classical
  choose a ha htail using fun z : K ↦ hlocal z z.property
  let U (z : K) := Metric.ball z.val (ℓ * a z / 4)
  obtain ⟨F, hcover⟩ := hK.elim_finite_subcover U (fun _ ↦ Metric.isOpen_ball)
    (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩,
      Metric.mem_ball_self (div_pos (mul_pos hℓ (ha ⟨z, hz⟩)) (by norm_num))⟩)
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hcover hz₀)
  obtain ⟨v, _, hmin⟩ := F.exists_min_image a ⟨i, hi⟩
  apply compact_separation_of_pointwise_gap P D dim K hK ⟨z₀, hz₀⟩ hℓ hp
    (fun _ ↦ a v / 2) continuousOn_const (fun _ _ ↦ half_pos (ha v))
  intro z hz c ε hε
  obtain ⟨w, hw, hball⟩ := mem_iUnion₂.mp (hcover hz)
  have hdist : dist z w.val / ℓ < a w / 4 := by
    apply (div_lt_iff₀ hℓ).mpr
    change dist z w.val < ℓ * a w / 4 at hball
    linarith only [hball, mul_comm ℓ (a w)]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htail w c)
    (fun _ ↦ measureReal_nonneg)
  intro n
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  let S := empiricalGram (D n c ω)
  have hS := empiricalGram_posSemidef (D n c ω)
  have h₁ := selectedRidgeRoot_sub_le_relative S hS ((0 : Fin 2).castLE (dim n))
    hℓ (hp w w.property) (hp z hz)
  have h₂ := selectedRidgeRoot_sub_le_relative S hS ((1 : Fin 2).castLE (dim n))
    hℓ (hp z hz) (hp w w.property)
  rw [dist_comm w.val z] at h₁
  change leadingRidgeGap (dim n) z.1 z.2 S < a v / 2 - ε at hω
  change leadingRidgeGap (dim n) w.val.1 w.val.2 S < a w
  unfold leadingRidgeGap at hω ⊢
  linarith only [h₁, h₂, hdist, hω, hε, hmin w hw]

namespace SphericalPath

/-- Positive pointwise gap bounds on the spherical path yield a sample gap
uniform on the closed path and simultaneous for both centering conventions. -/
theorem uniform_separation_of_local_gap (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (dim : ∀ n, 2 ≤ Fintype.card (J n))
    (hlocal : ∀ t ∈ Icc (1/10 : ℝ) 3, ∃ a > (0 : ℝ), ∀ c : Bool,
      Tendsto (fun n ↦ (P n).real {ω | leadingRidgeGap (dim n) (penalty t).1 (penalty t).2
        (empiricalGram (ccaAnalysisRows (R n) (μ n) c ω)) < a}) atTop (𝓝 0)) :
    ∃ g : ℝ, 0 < g ∧ Tendsto (fun n ↦ (P n).real {ω | ∀ c : Bool,
      uniformRidgeSeparation (ccaAnalysisRows (R n) (μ n) c ω) (dim n) path g}) atTop (𝓝 1) := by
  have hK : IsCompact path := isCompact_Icc.image (show Continuous penalty by unfold penalty; fun_prop)
  have hne : path.Nonempty := ⟨_, 3, ⟨by norm_num, le_rfl⟩, rfl⟩
  apply compact_separation_of_local_gap P (fun n c ↦ ccaAnalysisRows (R n) (μ n) c)
    dim path hK hne (by norm_num : (0 : ℝ) < 1/50)
  · rintro _ ⟨t, ⟨ht, _⟩, rfl⟩
    unfold penalty
    exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hlocal t ht

end SphericalPath
end Papers.arxiv_2612_50207
