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

public import Papers.arxiv_2610_02983.Transfer.StretchedTransportedData
public import Papers.arxiv_2610_02983.Transfer.StretchedHeatGeometry
public import Papers.arxiv_2610_02983.Spatial.StretchedHilbertDefect
public import Papers.arxiv_2610_02983.Transfer.BoxHeatStiffnessTransfer
public import Papers.arxiv_2610_02983.Spatial.StretchedRefinement

/-! Transfer of numerical data for each stretched grid to the heat equation on one chart box. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily

variable {d : ℕ} (F : ChartFamily (d + 1))

/-- Given the original numerical estimates on each grid's own domain, the fixed-box heat
estimate holds for both time orientations. The continuous phase and all three scale cutoffs
are chosen before the axis counts and time grid for the given physical observation region. -/
theorem heat_of_grid_numericalData {W : Set (SpatialCoordinates (d + 1))}
    (hW : IsOpen W) (hne : W.Nonempty) (hWS : W ⊆ F.physicalBox)
    (ω : Set (SpatialCoordinates (d + 1))) :
    ∃ (c : SpatialCoordinates (d + 1)) (l β qc : ℝ), c ∈ W ∧ ∃ hl : 1 ≤ l,
      0 < β ∧ β ≤ 1 ∧ 1 ≤ qc ∧
      (∀ x, -2 < interiorCarlemanProfile c l x ∧ interiorCarlemanProfile c l x ≤ -1) ∧
      let ρ := interiorSpatialProfile (volume.restrict F.physicalBox) c (zero_le_one.trans hl)
      ∀ (Ca Cs Ctime Csuper Cnum ε : ℝ) (ha : 0 ≤ Ca) (hs : 0 ≤ Cs),
        0 ≤ Ctime → 0 ≤ Csuper → 0 ≤ Cnum → 0 < ε →
      ∃ κ h0 Δ0 C : ℝ, 0 < κ ∧ 0 < h0 ∧ h0 ≤ 1 ∧ 0 < Δ0 ∧ Δ0 ≤ 1 ∧ 0 < C ∧
      ∀ (N : Fin (d + 1) → ℕ) (hN : ∀ j, 0 < N j),
      let G := F.grid N
      let e := F.grid_domain N hN
      let h := F.meshSize N
      let hh := F.meshSize_pos (Nat.succ_pos d) N hN
      h ≤ h0 → ∀ (g : TimeGrid) (w : TimeWeight),
      IntervalQClass w.q g.period β qc → g.dt ≤ Δ0 →
      w.max ≤ κ * min (h ^ (-(4 / 5 : ℝ))) (g.dt ^ (-(2 / 5 : ℝ))) →
      h * w.max ≤ ε ∧
      (let p := G.heatGeometryOn (openCoordinateBox_isOpen _ _) ρ w W ω hW.measurableSet
       Nonempty (Section5.NumericalData (boundedDirichletOriginalForm (openCoordinateBox_isOpen _ _)
         (Nat.succ_pos d) (openCoordinateBox_isBounded _ _))
         (G.domainBoundOnGrid e (openCoordinateBox_isOpen _ _) (openCoordinateBox_isBounded _ _)
           (Nat.succ_pos d) (F.physicalBox_domain_le_h2 (Nat.succ_pos d)))
         G.hilbertReconstruction G.hilbertOperator (G.hilbertDefect (Nat.succ_pos d))
         G.hilbertLoadInterface (G.hilbertObserve ω) g w (G.profileOnGrid e ρ) W hW.measurableSet
         p.state p.load p.control 2 Ctime Csuper Cnum h (heatErrorScales Ca Cs h ha hs hh.le)) →
       (∀ (s : Orientation) (f z : g.Sequence G.HilbertState),
         s.difference g z + g.map G.hilbertOperator z = f →
         p.nodeEnergy g (G.hilbertReconstructionOn e) z ≤ C * (p.loadSq g f +
           p.observationSq g (G.hilbertObserve ω) z)) ∧
       (∀ (s : Orientation) (z : g.Sequence G.HilbertState),
         p.nodeEnergy g (G.hilbertReconstructionOn e) z ≤ C *
           (g.weightedSq (p.node g p.state) (s.difference g z + g.map G.hilbertOperator z) +
             p.observationSq g (G.hilbertObserve ω) z))) := by
  let lo := fun j => F.coord j 0
  let hi := fun j => F.coord j 1
  let hS := openCoordinateBox_isOpen lo hi
  let hb := openCoordinateBox_isBounded lo hi
  let hD := F.physicalBox_domain_le_h2 (Nat.succ_pos d)
  obtain ⟨c, l, β, qc, hc, hl, hβ, hβ1, hqc, hphase, H⟩ :=
    box_heat_estimates_of_numericalData lo hi F.physicalBox_endpoints hW hne hWS
  refine ⟨c, l, β, qc, hc, hl, hβ, hβ1, hqc, hphase, ?_⟩
  let ρ := interiorSpatialProfile (volume.restrict F.physicalBox) c (zero_le_one.trans hl)
  dsimp only
  intro Ca Cs Ctime Csuper Cnum ε ha hs hCt hCs hCn hε
  obtain ⟨κ, h0, Δ0, C, hκ, hh0, hh01, hΔ0, hΔ01, hC, transfer⟩ :=
    H Ca Cs Ctime Csuper ε Cnum ha hs hCt hCs hε hCn
  refine ⟨κ, h0, Δ0, C, hκ, hh0, hh01, hΔ0, hΔ01, hC, ?_⟩
  intro N hN hh0' g w hq hdt hscale
  let G := F.grid N
  let e := F.grid_domain N hN
  let h := F.meshSize N
  have hh := F.meshSize_pos (Nat.succ_pos d) N hN
  obtain ⟨hsmall, applyTransfer⟩ := transfer h hh hh0' g w hq hdt hscale
  refine ⟨hsmall, ?_⟩
  let p := G.heatGeometryOn hS ρ w W ω hW.measurableSet
  intro hnum
  obtain ⟨ND⟩ := (G.numericalDataOn_iff e hS hb (Nat.succ_pos d) hD
    (G.hilbertDefect (Nat.succ_pos d)) (G.hilbertObserve ω) g w ρ W hW.measurableSet
    p.state p.load p.control 2 Ctime Csuper Cnum h (heatErrorScales Ca Cs h ha hs hh.le)).2 hnum
  exact applyTransfer G.HilbertState (G.HilbertControl ω) (G.hilbertReconstructionOn e)
    G.hilbertOperator (G.hilbertDefect (Nat.succ_pos d)) (G.hilbertLoadOn e) (G.hilbertObserve ω)
    p.state p.control p.state_definite p.control_definite (G.hilbertLoadOn_Γ e) ND

end Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily
