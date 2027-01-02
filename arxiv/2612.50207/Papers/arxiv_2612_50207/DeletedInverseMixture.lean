/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Papers.arxiv_2612_50207.SphericalPriorSubcriticalGap
import Mathlib.Tactic

/-! # Passing measurable Gaussian data events to the spherical prior -/
@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-- A bound valid asymptotically along every deterministic sequence of population
directions also holds after averaging the Gaussian sampling law over the sphere prior. -/
theorem sphericalDataLaw_vanishing_of_all_directions (p q : ℕ → ℕ) (ρ : ℝ)
    (E : ∀ n, Set (SphericalSample n (p n) (q n))) (hm : ∀ n, MeasurableSet (E n))
    (h : ∀ θ : ∀ n, SphericalParameters (p n) (q n),
      Tendsto (fun n ↦ sphericalSamplingKernel n (p n) (q n) ρ (θ n) (E n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ sphericalDataLaw n (p n) (q n) ρ (E n)) atTop (𝓝 0) := by
  classical
  apply tendsto_order.2
  constructor
  · intro a ha
    exact (not_lt_of_ge (zero_le : 0 ≤ a) ha).elim
  · intro b hb
    obtain ⟨a,ha,hab⟩ := exists_between hb
    let Q := fun n (θ : SphericalParameters (p n) (q n)) ↦
      sphericalSamplingKernel n (p n) (q n) ρ θ (E n)
    let θ := fun n ↦ if hs : ∃ z, a ≤ Q n z then hs.choose else Classical.arbitrary _
    filter_upwards [(tendsto_order.1 (h θ)).2 a ha] with n hn
    change Q n (θ n) < a at hn
    have hall (z : SphericalParameters (p n) (q n)) : Q n z ≤ a := by
      by_contra! hz
      have hs : ∃ z, a ≤ Q n z := ⟨z,hz.le⟩
      exact (not_le_of_gt hn) (by simpa only [θ, dite_eq_left hs] using hs.choose_spec)
    apply lt_of_le_of_lt _ hab
    rw [sphericalDataLaw, dataParameterLaw, Measure.fst_map_swap, Measure.snd_apply (hm n),
      Measure.compProd_apply (measurable_snd (hm n))]
    change (∫⁻ z, Q n z ∂sphericalDirectionPrior (p n) (q n)) ≤ a
    exact (lintegral_mono (g := fun _ ↦ a) hall).trans_eq (by simp)

end Papers.arxiv_2612_50207
