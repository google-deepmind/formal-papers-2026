/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PerformanceCoordinate
import Mathlib.Tactic

/-! # Continuity of the limiting leading root in the two ridge penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set Filter
open scoped Topology

/-- The scalar coordinate of the leading root varies continuously with the two positive
penalties, including when the signal is exactly at the detection threshold. -/
theorem performanceCoordinate_continuousAt {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) :
    ContinuousAt (performanceCoordinate g k ρ) z := by
  let W := performanceCoordinate g k ρ
  let E := stationaryPoint g k
  let C (p : ℝ × ℝ) := scalarCriticalSquaredCorrelation g k p.1 p.2
  have spec (p : ℝ × ℝ) (h₁ : 0 < p.1) (h₂ : 0 < p.2) :
      0 < W p ∧ W p ≤ E p ∧ ρ^2 ≤ C p (W p) ∧ (W p < E p → C p (W p) = ρ^2) :=
    performanceCoordinate_spec hg hk h₁ h₂
  have anti (p : ℝ × ℝ) (h₁ : 0 < p.1) (h₂ : 0 < p.2) : StrictAntiOn (C p) (Ioi 0) :=
    scalarCriticalSquaredCorrelation_strictAntiOn hg hk h₁ h₂
  have cont (w : ℝ) (hw : 0 < w) : ContinuousAt (fun p ↦ C p w) z :=
    scalarCriticalSquaredCorrelation_penalty_continuousAt hg hk hx hy hw
  have edge : ContinuousAt E z := (stationaryPoint_analyticOnNhd hg hk z ⟨hx, hy⟩).continuousAt
  have pos := (continuous_fst.continuousAt.tendsto.eventually_const_lt hx).and
    (continuous_snd.continuousAt.tendsto.eventually_const_lt hy)
  obtain ⟨hw, hwe, hc, hint⟩ := spec z hx hy
  apply tendsto_order.2
  constructor
  · intro a ha
    by_cases ha₀ : 0 < a
    · have hlevel : ρ^2 < C z a := hc.trans_lt (anti z hx hy ha₀ hw ha)
      filter_upwards [pos, edge.tendsto.eventually_const_lt (ha.trans_le hwe),
        (cont a ha₀).tendsto.eventually_const_lt hlevel] with p hp he hca
      obtain ⟨hpw, _, _, hpi⟩ := spec p hp.1 hp.2
      by_contra! hle
      have hcomp := (anti p hp.1 hp.2).antitoneOn hpw ha₀ hle
      exact (not_lt_of_ge hcomp) ((hpi (hle.trans_lt he)).trans_lt hca)
    · filter_upwards [pos] with p hp
      exact (le_of_not_gt ha₀).trans_lt (spec p hp.1 hp.2).1
  · intro b hb
    rcases hwe.lt_or_eq with hi | he
    · have hb₀ := hw.trans hb
      have hlevel : C z b < ρ^2 := (anti z hx hy hw hb₀ hb).trans_eq (hint hi)
      filter_upwards [pos, (cont b hb₀).tendsto.eventually_lt_const hlevel] with p hp hcb
      obtain ⟨hpw, _, hpc, _⟩ := spec p hp.1 hp.2
      by_contra! hle
      exact (not_lt_of_ge (hpc.trans ((anti p hp.1 hp.2).antitoneOn hb₀ hpw hle))) hcb
    · have heb : E z < b := he.symm.trans_lt hb
      filter_upwards [pos, edge.tendsto.eventually_lt_const heb] with p hp heb
      exact (spec p hp.1 hp.2).2.1.trans_lt heb

/-- The limiting leading ridge root at signal correlation `ρ` and penalty pair `z`. -/
noncomputable def fullRootLimit (g k ρ : ℝ) (z : ℝ × ℝ) : ℝ :=
  scalarSpectral g k z.1 z.2 (performanceCoordinate g k ρ z)

/-- The limiting full leading root is continuous throughout the positive penalty quadrant. -/
theorem fullRootLimit_continuousAt {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) :
    ContinuousAt (fullRootLimit g k ρ) z := by
  have hw := (performanceCoordinate_spec (ρ := ρ) hg hk hx hy).1
  let pair (p : ℝ × ℝ) := (p, performanceCoordinate g k ρ p)
  have hpair : ContinuousAt pair z :=
    continuousAt_id.prodMk (performanceCoordinate_continuousAt hg hk hx hy)
  exact (scalarSpectral_joint_analyticAt hg hk hx hy hw).continuousAt.comp (f := pair) hpair

end Papers.arxiv_2612_50207.SphericalDesign
