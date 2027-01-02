/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! # Uniform convergence from limits along convergent penalty sequences -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set
open scoped Topology

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A limit along all full sequences implies the same limit along a subsequence
of sample sizes: put the limiting parameter at the unused sample sizes. -/
private theorem moving_subsequence {K : Set X} {f : ℕ → X → Y} {g : X → Y}
    (h : ∀ (u : ℕ → X), (∀ n, u n ∈ K) → ∀ z ∈ K, Tendsto u atTop (𝓝 z) →
      Tendsto (fun n ↦ f n (u n)) atTop (𝓝 (g z)))
    (u : ℕ → X) (huK : ∀ k, u k ∈ K) (z : X) (hz : z ∈ K) (hu : Tendsto u atTop (𝓝 z))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) : Tendsto (fun k ↦ f (φ k) (u k)) atTop (𝓝 (g z)) := by
  classical
  let v (n : ℕ) : X := if e : ∃ k, φ k = n then u e.choose else z
  have sub (k : ℕ) : v (φ k) = u k := by
    have e : ∃ j, φ j = φ k := ⟨k, rfl⟩
    simp only [v, dite_eq_left e, hφ.injective e.choose_spec]
  have hvK (n : ℕ) : v n ∈ K := by
    dsimp only [v]
    split <;> first | exact huK _ | exact hz
  have hv : Tendsto v atTop (𝓝 z) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hu ε hε
    refine ⟨φ N, fun n hn ↦ ?_⟩
    dsimp only [v]
    split
    next e => exact hN _ (hφ.le_iff_le.mp (e.choose_spec.symm ▸ hn))
    next => simpa only [dist_self] using hε
  have hfull := (h v hvK z hz hv).comp hφ.tendsto_atTop
  exact hfull.congr fun k ↦ congrArg (f (φ k)) (sub k)

/-- If every convergent parameter sequence gives the claimed moving limit, then
the limiting function is continuous on the compact set and convergence there is
uniform. No continuity of the finite-sample or limiting functions is assumed. -/
theorem compact_uniform_of_sequential (K : Set X) (hK : IsCompact K)
    (f : ℕ → X → Y) (g : X → Y)
    (h : ∀ (u : ℕ → X), (∀ n, u n ∈ K) → ∀ z ∈ K, Tendsto u atTop (𝓝 z) →
      Tendsto (fun n ↦ f n (u n)) atTop (𝓝 (g z))) :
    ContinuousOn g K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ K, dist (f n z) (g z) < ε := by
  classical
  have along (u : ℕ → X) (huK : ∀ k, u k ∈ K) (z : X) (hz : z ∈ K)
      (hu : Tendsto u atTop (𝓝 z)) : Tendsto (g ∘ u) atTop (𝓝 (g z)) := by
    have point (k : ℕ) : ∀ᶠ m in atTop, dist (f m (u k)) (g (u k)) < 1 / ((k:ℝ)+1) :=
      Metric.tendsto_nhds.mp (h (fun _ ↦ u k) (fun _ ↦ huK k) (u k) (huK k) tendsto_const_nhds)
        _ (by positivity)
    obtain ⟨φ,hφ,hclose⟩ := extraction_forall_of_eventually point
    apply (moving_subsequence h u huK z hz hu φ hφ).congr_dist
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hclose k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro u z hu
    exact along (fun n ↦ (u n).val) (fun n ↦ (u n).property) z.val z.property
      (continuous_subtypeVal.continuousAt.tendsto.comp hu)
  · intro ε hε
    by_contra fail
    obtain ⟨φ,hφ,hex⟩ := extraction_of_frequently_atTop (not_eventually.mp fail)
    have bad (k : ℕ) : ∃ z ∈ K, ε ≤ dist (f (φ k) z) (g z) := by
      have hbad := hex k
      push Not at hbad
      exact hbad
    choose u huK hbad using bad
    obtain ⟨z,hz,ψ,hψ,hu⟩ := hK.tendsto_subseq huK
    have hf := moving_subsequence h (u ∘ ψ) (fun k ↦ huK (ψ k)) z hz hu (φ ∘ ψ) (hφ.comp hψ)
    have hg := along (u ∘ ψ) (fun k ↦ huK (ψ k)) z hz hu
    have hd := hf.dist hg
    rw [dist_self] at hd
    obtain ⟨k,hk⟩ := (hd.eventually_lt_const hε).exists
    exact (not_lt_of_ge (hbad (ψ k))) hk

end Papers.arxiv_2612_50207
