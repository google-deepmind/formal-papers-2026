module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Transfer.StretchedChartNumericalData

/-! The box heat Carleman estimate for conservative differences on smoothly stretched grids. -/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily

variable {d : ℕ} (F : ChartFamily (d + 1))

/-- Remark 6.1. For smooth axis charts with positive lower derivative and comparable
axis counts, both fully discrete heat estimates have the same physical-mesh and time-step
powers as on the uniform Cartesian grid. All constants precede both discretizations. -/
theorem physical_box_heat_estimates {γ : ℝ} (hγ : 0 < γ)
    {W ω : Set (SpatialCoordinates (d + 1))} (hW : IsOpen W) (hne : W.Nonempty)
    (hWS : W ⊆ F.physicalBox) (hω : IsOpen ω) (hinc : closure W ⊆ ω) :
    ∃ (c : SpatialCoordinates (d + 1)) (l β qc κ h0 Δ0 C : ℝ), c ∈ W ∧ ∃ hl : 1 ≤ l,
      0 < β ∧ β ≤ 1 ∧ 1 ≤ qc ∧ 0 < κ ∧ 0 < h0 ∧ h0 ≤ 1 ∧ 0 < Δ0 ∧ Δ0 ≤ 1 ∧ 0 < C ∧
      (∀ x, -2 < interiorCarlemanProfile c l x ∧ interiorCarlemanProfile c l x ≤ -1) ∧
      let ρ := interiorSpatialProfile (volume.restrict F.physicalBox) c (zero_le_one.trans hl)
      ∀ (N : Fin (d + 1) → ℕ) (hN : ∀ j, 0 < N j), (∀ j k, (N j : ℝ) ≤ γ * N k) →
      let G := F.grid N
      let e := F.grid_domain N hN
      let h := F.meshSize N
      h ≤ h0 → ∀ (g : TimeGrid) (w : TimeWeight), IntervalQClass w.q g.period β qc →
      g.dt ≤ Δ0 → w.max ≤ κ * min (h ^ (-(4 / 5 : ℝ))) (g.dt ^ (-(2 / 5 : ℝ))) →
      let p := G.heatGeometryOn (openCoordinateBox_isOpen _ _) ρ w W ω hW.measurableSet
      (∀ (s : Orientation) (f z : g.Sequence G.HilbertState),
        s.difference g z + g.map G.hilbertOperator z = f →
        p.nodeEnergy g (G.hilbertReconstructionOn e) z ≤
          C * (p.loadSq g f + p.observationSq g (G.hilbertObserve ω) z)) ∧
      ∀ (s : Orientation) (z : g.Sequence G.HilbertState),
        p.nodeEnergy g (G.hilbertReconstructionOn e) z ≤ C *
          (g.weightedSq (p.node g p.state) (s.difference g z + g.map G.hilbertOperator z) +
            p.observationSq g (G.hilbertObserve ω) z) := by
  obtain ⟨c, l, β, qc, hc, hl, hβ, hβ1, hqc, hphase, transfer⟩ :=
    F.heat_of_grid_numericalData hW hne hWS ω
  let ρ := interiorSpatialProfile (volume.restrict F.physicalBox) c (zero_le_one.trans hl)
  have smooth : ContDiffOn ℝ 2 ρ.value (closure F.physicalBox) :=
    ((interiorCarlemanProfile_contDiff c l).of_le (by norm_num)).contDiffOn
  have hcompact : IsCompact (closure W) := ((openCoordinateBox_isBounded _ _).subset hWS
    ).isCompact_closure
  obtain ⟨ε, hε, Ca, Cs, ha, hs, Ctime, hCt, Csuper, hCs, Cnum, hCn, data⟩ :=
    F.physical_numerical_data hγ hβ ρ smooth W ω hW.measurableSet hcompact hω hinc
  obtain ⟨κ, h0, Δ0, C, hκ, hh0, hh1, hΔ0, hΔ1, hC, applyTransfer⟩ :=
    transfer Ca Cs Ctime Csuper Cnum ε ha hs hCt.le hCs.le (zero_le_one.trans hCn) hε
  refine ⟨c, l, β, qc, κ, h0, Δ0, C, hc, hl, hβ, hβ1, hqc, hκ, hh0, hh1, hΔ0, hΔ1, hC,
    hphase, ?_⟩
  dsimp only
  intro N hN hratio hh g w hq hdt hscale
  obtain ⟨hsmall, finish⟩ := applyTransfer N hN hh g w hq hdt hscale
  exact finish (data N hN hratio g w hq.toRegularity hsmall)

end Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily
