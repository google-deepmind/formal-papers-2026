/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.HatCriticalPointStability
public import Papers.arxiv_2612_50207.HatLimitCrossing
public import Papers.arxiv_2612_50207.ConditionalEdgeResidual
import Mathlib.Tactic

/-! # Conditional edge limits from the one-view hat spectrum -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology

/-- At a fixed interior level, convergence of the empirical hat spectrum and its
largest eigenvalue gives convergence of the critical point and the shifted edge.
The limiting critical point is specified by the population scalar equation. -/
theorem hatSpectral_fixedLevel_tendsto {α : Type*} (l : Filter α) (N p : α → ℕ)
    (h : ∀ a, Fin (N a) → ℝ) (x : α → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {γ H t u x₀ : ℝ} (ht : 0 < t) (hH : t^2 < H) (hγ₀ : 0 < γ)
    (hu : u ∈ Ioo 0 (t/(H-t^2))) (hmax : Tendsto (fun a ↦ ⨆ j, h a j) l (𝓝 H))
    (hdim : ∀ᶠ a in l, 0 < N a ∧ 0 < p a)
    (hγ : Tendsto (fun a ↦ (p a : ℝ)/N a) l (𝓝 γ)) (hx : Tendsto x l (𝓝 x₀))
    (hnn : ∀ᶠ a in l, ∀ j, 0 ≤ h a j) (hs : ∀ᵐ s ∂μ, s ∈ Icc 0 H)
    (hw : HasWeakHatLimit l N h μ) (hroot : hatLimitEquation μ t u = γ) :
    Tendsto (fun a ↦ finiteSchurCriticalPoint (p a) (h a) t) l (𝓝 u) ∧
    Tendsto (fun a ↦ finiteShiftedEdge (p a) (x a) (h a) t) l
      (𝓝 (t*x₀ + hatLimitMap μ γ t u)) := by
  have tests {v : ℝ} (hv : v ∈ Ioo 0 (t/(H-t^2))) := hatSpectral_fixed_tests
    l N h (fun a ↦ (p a : ℝ)/N a) μ hγ ht hH hv.1 hv.2 hmax hnn hs hw
  obtain ⟨hlo,hhi⟩ := hatLimitEquation_crossing μ hs ht hH hγ₀ hu hroot
  have htest := tests hu
  apply finiteSchurCriticalPoint_shiftedEdge_tendsto l N p h x ht hH hu hmax hdim hγ hx
  · intro v hv
    exact ((tests ⟨hv.1,hv.2.trans hu.2⟩).1).eventually_lt hγ (hlo v hv)
  · intro v hv
    exact hγ.eventually_lt (tests ⟨hu.1.trans hv.1,hv.2⟩).1 (hhi v hv)
  · exact htest.2
  · simpa only [hroot] using htest.1

/-- If the population shifted edge vanishes at this level, the same spectral inputs
give convergence of the finite conditional edge to it. -/
theorem hatSpectral_edge_tendsto {α : Type*} (l : Filter α) (N p : α → ℕ)
    (h : ∀ a, Fin (N a) → ℝ) (x : α → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {γ H t u x₀ : ℝ} (ht : 0 < t) (hH : t^2 < H) (hγ₀ : 0 < γ) (hx₀ : 0 < x₀)
    (hu : u ∈ Ioo 0 (t/(H-t^2))) (hmax : Tendsto (fun a ↦ ⨆ j, h a j) l (𝓝 H))
    (hdim : ∀ᶠ a in l, 0 < N a ∧ 0 < p a)
    (hγ : Tendsto (fun a ↦ (p a : ℝ)/N a) l (𝓝 γ)) (hx : Tendsto x l (𝓝 x₀))
    (hnn : ∀ᶠ a in l, ∀ j, 0 ≤ h a j) (hs : ∀ᵐ s ∂μ, s ∈ Icc 0 H)
    (hw : HasWeakHatLimit l N h μ) (hroot : hatLimitEquation μ t u = γ)
    (hzero : t*x₀ + hatLimitMap μ γ t u = 0) :
    Tendsto (fun a ↦ finiteSchurCriticalPoint (p a) (h a) t) l (𝓝 u) ∧
    Tendsto (fun a ↦ finiteShiftedEdge (p a) (x a) (h a) t) l (𝓝 0) ∧
    Tendsto (fun a ↦ finiteConditionalEdge (p a) (x a) (h a)) l (𝓝 t) := by
  obtain ⟨hcrit,hL⟩ := hatSpectral_fixedLevel_tendsto l N p h x μ ht hH hγ₀ hu hmax hdim
    hγ hx hnn hs hw hroot
  rw [hzero] at hL
  exact ⟨hcrit,hL,finiteConditionalEdge_tendsto_of_residual l N p h x ht hH hx₀
    hmax hdim hx hnn hL⟩

end Papers.arxiv_2612_50207
