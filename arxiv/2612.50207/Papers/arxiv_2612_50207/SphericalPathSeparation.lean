/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalBranch
public import Papers.arxiv_2612_50207.CompactRootSeparation
import Mathlib.Tactic

/-! # Uniform separation on the spherical path (Proposition B.1)

The numerical certificate and the passage to a common gap are proved in Lean.
The physical branch characterization, continuity of the spectral limits, and
two fixed-penalty spectral tails are the explicit inputs from Appendix A and
the Schur-complement argument of Lemma B.2.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalPath

open Matrix Set Filter MeasureTheory
open scoped Topology

/-- Penalty pairs on the spherical path from parameter one tenth to three. -/
noncomputable def path : Set (ℝ × ℝ) := penalty '' Icc (1/10 : ℝ) 3

/-- The limiting oracle penalty pair belongs to the spherical path. -/
theorem oracle_on_path : (1-(4/5:ℝ)^2)/(4/5)^2 = 9/16 ∧ penalty (9/16) ∈ path := by
  exact ⟨by norm_num, ⟨9/16, ⟨by norm_num, by norm_num⟩, rfl⟩⟩

/-- Fixed-penalty inputs about the physical edge and the signal equation. The
edge and signal arguments are parameters w, before conversion to spectral values. -/
structure PhysicalBranch (edge signal : ℝ → ℝ) : Prop where
  edge_pos : ∀ t ∈ Icc (1/10 : ℝ) 3, 0 < edge t
  edge_singular : ∀ t ∈ Icc (1/10 : ℝ) 3, (stabilityAt t (edge t)).det = 0
  spectral_order : ∀ t ∈ Icc (1/10 : ℝ) 3, StrictAntiOn (spectralValue t) (Ioc 0 (edge t))
  signal_eq : ∀ t ∈ Icc (1/10 : ℝ) 3, criticalAt t (edge t) < (4/5:ℝ)^2 →
    0 < signal t ∧ criticalAt t (signal t) = (4/5:ℝ)^2
  continuous_gap : ContinuousOn (fun t ↦ spectralValue t (signal t) - spectralValue t (edge t))
    (Icc (1/10 : ℝ) 3)

/-- The limiting gap attains a strictly positive minimum on the closed path. -/
theorem PhysicalBranch.minimum_gap_pos {edge signal : ℝ → ℝ} (h : PhysicalBranch edge signal) :
    ∃ t ∈ Icc (1/10 : ℝ) 3, 0 < spectralValue t (signal t) - spectralValue t (edge t) ∧
      ∀ u ∈ Icc (1/10 : ℝ) 3, spectralValue t (signal t) - spectralValue t (edge t) ≤
        spectralValue u (signal u) - spectralValue u (edge u) := by
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (1/10 : ℝ) 3).Nonempty from ⟨3, by norm_num⟩) h.continuous_gap
  refine ⟨t,ht,sub_pos.mpr ?_,fun _ hu ↦ hmin hu⟩
  exact (informative_of_edge ht (h.edge_pos t ht) (h.edge_singular t ht)
    (h.spectral_order t ht) (h.signal_eq t ht)).2.2

/-- From the two one-sided, fixed-penalty sample-root limits, uniform separation
holds on the full path, simultaneously for known means and sample centering. -/
theorem uniform_separation {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] {p q : ℕ → ℕ}
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n) ⊕ Fin (q n)))
    (μ : ∀ n, EuclideanSpace ℝ (Fin (p n) ⊕ Fin (q n)))
    (dim : ∀ n, 2 ≤ Fintype.card (Fin (p n) ⊕ Fin (q n)))
    (edge signal : ℝ → ℝ) (h : PhysicalBranch edge signal)
    (hfirst : ∀ t ∈ Icc (1/10 : ℝ) 3, ∀ c : Bool, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | selectedRidgeRoot (penalty t).1 (penalty t).2
        ((0 : Fin 2).castLE (dim n)) (empiricalGram (ccaAnalysisRows (R n) (μ n) c ω)) <
        spectralValue t (signal t) - ε}) atTop (𝓝 0))
    (hsecond : ∀ t ∈ Icc (1/10 : ℝ) 3, ∀ c : Bool, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | spectralValue t (edge t) + ε <
        selectedRidgeRoot (penalty t).1 (penalty t).2 ((1 : Fin 2).castLE (dim n))
          (empiricalGram (ccaAnalysisRows (R n) (μ n) c ω))}) atTop (𝓝 0)) :
    ∃ g : ℝ, 0 < g ∧ Tendsto (fun n ↦ (P n).real {ω | ∀ c : Bool,
      uniformRidgeSeparation (ccaAnalysisRows (R n) (μ n) c ω) (dim n) path g}) atTop (𝓝 1) := by
  let back (z : ℝ × ℝ) := 5*z.1
  have inv (t : ℝ) : back (penalty t) = t := by unfold back penalty; dsimp; ring
  let f (t : ℝ) := spectralValue t (signal t) - spectralValue t (edge t)
  have compact : IsCompact path := isCompact_Icc.image (show Continuous penalty by unfold penalty; fun_prop)
  have ne : path.Nonempty := ⟨_, 3, ⟨by norm_num, le_rfl⟩, rfl⟩
  have pos : ∀ z ∈ path, 1/50 ≤ z.1 ∧ 1/50 ≤ z.2 := by
    rintro _ ⟨t,⟨hl,_⟩,rfl⟩
    unfold penalty
    exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  apply compact_separation_of_pointwise_gap P (fun n c ↦ ccaAnalysisRows (R n) (μ n) c)
    dim path compact ne (by norm_num : (0:ℝ) < 1/50) pos (f ∘ back)
  · apply h.continuous_gap.comp (show ContinuousOn back path by unfold back; fun_prop)
    rintro _ ⟨t,ht,rfl⟩
    simpa only [inv] using ht
  · rintro _ ⟨t,ht,rfl⟩
    simp only [Function.comp_apply, inv, f, sub_pos]
    exact (informative_of_edge ht (h.edge_pos t ht) (h.edge_singular t ht)
      (h.spectral_order t ht) (h.signal_eq t ht)).2.2
  · rintro _ ⟨t,ht,rfl⟩ c ε hε
    have hl := hfirst t ht c (ε/2) (half_pos hε)
    have hu := hsecond t ht c (ε/2) (half_pos hε)
    have hall := hl.add hu
    rw [zero_add] at hall
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hall (fun _ ↦ measureReal_nonneg)
    intro n
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    intro ω hω
    simp only [Function.comp_apply, inv, leadingRidgeGap, mem_ofPred_eq, f] at hω
    simp only [mem_union, mem_ofPred_eq]
    by_contra! hn
    linarith only [hn.1, hn.2, hω]

end Papers.arxiv_2612_50207.SphericalPath
