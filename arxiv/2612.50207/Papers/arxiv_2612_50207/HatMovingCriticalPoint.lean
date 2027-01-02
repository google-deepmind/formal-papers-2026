/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.HatSpectralEdgeLimit
public import Papers.arxiv_2612_50207.HatMovingKernels
public import Papers.arxiv_2612_50207.HatCriticalPointStability
import Mathlib.Tactic

/-! # Convergence of the finite critical point at varying levels -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set MeasureTheory
open scoped Topology

/-- If the spectral level varies and converges to an interior level, the finite
critical point still converges to the population solution. No independence
between the level and the empirical spectrum is required. -/
theorem finiteSchurCriticalPoint_tendsto_moving {α : Type*} (l : Filter α) (N p : α → ℕ)
    (h : ∀ a, Fin (N a) → ℝ) (T : α → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {γ H t u : ℝ} (ht : 0 < t) (hH : t^2 < H) (hγ₀ : 0 < γ)
    (hu : u ∈ Ioo 0 (t/(H-t^2))) (hT : Tendsto T l (𝓝 t))
    (hmax : Tendsto (fun a ↦ ⨆ j, h a j) l (𝓝 H))
    (hdim : ∀ᶠ a in l, 0 < N a ∧ 0 < p a)
    (hγ : Tendsto (fun a ↦ (p a : ℝ)/N a) l (𝓝 γ))
    (hnn : ∀ᶠ a in l, ∀ j, 0 ≤ h a j) (hs : ∀ᵐ s ∂μ, s ∈ Icc 0 H)
    (hw : HasWeakHatLimit l N h μ) (hroot : hatLimitEquation μ t u = γ) :
    Tendsto (fun a ↦ finiteSchurCriticalPoint (p a) (h a) (T a)) l (𝓝 u) := by
  have htest {v : ℝ} (hv : v ∈ Ioo 0 (t/(H-t^2))) :
      Tendsto (fun a ↦ finiteEdgeEquation (finiteSchurWeights (h a) (T a)) v)
        l (𝓝 (hatLimitEquation μ t v)) :=
    hatSpectral_moving_equation l N h T (fun _ ↦ v) μ hT tendsto_const_nhds
      ht hH hv hmax hnn hs hw
  have ht₂ : Tendsto (fun a ↦ (T a)^2) l (𝓝 (t^2)) := hT.pow 2
  have hpole : Tendsto (fun a ↦ T a / ((⨆ j, h a j)-(T a)^2)) l (𝓝 (t/(H-t^2))) :=
    hT.div (hmax.sub ht₂) (sub_pos.mpr hH).ne'
  have hpos := hT.eventually_const_lt ht
  have htop := ht₂.eventually_lt hmax hH
  obtain ⟨hlo, hhi⟩ := hatLimitEquation_crossing μ hs ht hH hγ₀ hu hroot
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨v, hbv, hvu⟩ := exists_between (max_lt hu.1 hb)
    have hv₀ := (le_max_left _ _).trans_lt hbv
    have hvp := hvu.trans hu.2
    have hsign := (htest ⟨hv₀, hvp⟩).eventually_lt hγ (hlo v ⟨hv₀, hvu⟩)
    filter_upwards [hdim, hpos, htop, hpole.eventually_const_lt hvp, hsign]
      with a ha hta hma hva hFa
    have hsel := finiteSchurCriticalPoint_spec ha.1 ha.2 (h a) hta ((Real.lt_sqrt hta.le).mpr hma)
    have hmono := schurTrial_strictMono ha.1 (h a) hta hma
    exact ((le_max_right _ _).trans_lt hbv).trans
      ((hmono.lt_iff_lt ⟨hv₀, hva⟩ hsel.1).mp (hFa.trans_eq hsel.2.symm))
  · intro b hb
    obtain ⟨v, huv, hvb⟩ := exists_between (lt_min hb hu.2)
    have hvp := hvb.trans_le (min_le_right _ _)
    have hv₀ := hu.1.trans huv
    have hsign := hγ.eventually_lt (htest ⟨hv₀, hvp⟩) (hhi v ⟨huv, hvp⟩)
    filter_upwards [hdim, hpos, htop, hpole.eventually_const_lt hvp, hsign]
      with a ha hta hma hva hFa
    have hsel := finiteSchurCriticalPoint_spec ha.1 ha.2 (h a) hta ((Real.lt_sqrt hta.le).mpr hma)
    have hmono := schurTrial_strictMono ha.1 (h a) hta hma
    exact ((hmono.lt_iff_lt hsel.1 ⟨hv₀, hva⟩).mp (hsel.2.trans_lt hFa)).trans
      (hvb.trans_le (min_le_left _ _))

end Papers.arxiv_2612_50207
