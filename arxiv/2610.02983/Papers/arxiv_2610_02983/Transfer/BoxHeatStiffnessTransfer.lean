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

public import Papers.arxiv_2610_02983.Transfer.BoxHeatContinuous
public import Papers.arxiv_2610_02983.Transfer.StretchedHeatScale
public import Papers.arxiv_2610_02983.Transfer.HeatScaleUniform
public import Papers.arxiv_2610_02983.Spatial.BoxAnalyticData
public import Papers.arxiv_2610_02983.Geometry.BoxLipschitzDomain

/-! The box heat transfer with a diagonal load and a quadratic stiffness defect. -/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983.StretchedCartesian

/-- The fixed box supplies the continuous estimate and the elliptic estimates. A numerical
realization with an identity nodal load and quadratic mass and stiffness errors therefore
has both node estimates for the heat exponents, with cutoffs uniform over all its meshes. -/
theorem box_heat_estimates_of_numericalData {d : ℕ}
    (lo hi : Fin (d + 1) → ℝ) (hpos : ∀ i, lo i < hi i)
    {W : Set (SpatialCoordinates (d + 1))} (hW : IsOpen W) (hne : W.Nonempty)
    (hWS : W ⊆ openCoordinateBox lo hi) :
    ∃ (c : SpatialCoordinates (d + 1)) (l β qc : ℝ), c ∈ W ∧ ∃ hl : 1 ≤ l,
      0 < β ∧ β ≤ 1 ∧ 1 ≤ qc ∧
      (∀ x, -2 < interiorCarlemanProfile c l x ∧ interiorCarlemanProfile c l x ≤ -1) ∧
      let hS := openCoordinateBox_isOpen lo hi
      let B := boundedDirichletOriginalForm hS (Nat.zero_lt_succ d)
        (openCoordinateBox_isBounded lo hi)
      let hD := box_dirichlet_domain_le_h2 (Nat.zero_lt_succ d) lo hi hpos
      let ρ := interiorSpatialProfile (volume.restrict (openCoordinateBox lo hi)) c
        (zero_le_one.trans hl)
      ∀ (Ca Cs Ctime Csuper ε Cnum : ℝ) (ha : 0 ≤ Ca) (hs : 0 ≤ Cs),
        0 ≤ Ctime → 0 ≤ Csuper → 0 < ε → 0 ≤ Cnum →
      ∃ κ h0 Δ0 C : ℝ, 0 < κ ∧ 0 < h0 ∧ h0 ≤ 1 ∧ 0 < Δ0 ∧ Δ0 ≤ 1 ∧ 0 < C ∧
      ∀ (h : ℝ) (hh : 0 < h), h ≤ h0 →
      ∀ (g : TimeGrid) (w : TimeWeight), IntervalQClass w.q g.period β qc → g.dt ≤ Δ0 →
        w.max ≤ κ * min (h ^ (-(4 / 5 : ℝ))) (g.dt ^ (-(2 / 5 : ℝ))) →
        h * w.max ≤ ε ∧
      ∀ (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
        [AddCommGroup Y] [Module ℝ Y] (r : Reconstruction B.V X) (A : X →ₗ[ℝ] X)
        (b : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (L : LoadInterface r X) (Bstar : X →ₗ[ℝ] Y)
        (state : ℝ → Seminorm ℝ X) (control : ℝ → Seminorm ℝ Y)
        (hstate : ∀ t z, state t z = 0 → z = 0)
        (hcontrol : ∀ t z, control t z = 0 → z = 0),
        (∀ x, L.Γ x = x) →
        Section5.NumericalData B hD r A b L Bstar g w ρ W hW.measurableSet state state control
          2 Ctime Csuper Cnum h (heatErrorScales Ca Cs h ha hs hh.le) →
        let p := sobolevGeometry (a := CarlemanExponents.heat) hS
          (ae_restrict_mem hS.measurableSet) B.sobolev w ρ heatDifferentialFamily W
          hW.measurableSet state state control hstate hstate hcontrol
        (∀ (s : Orientation) (f z : g.Sequence X), s.difference g z + g.map A z = f →
          p.nodeEnergy g r z ≤ C * (p.loadSq g f + p.observationSq g Bstar z)) ∧
        ∀ (s : Orientation) (z : g.Sequence X), p.nodeEnergy g r z ≤ C *
          (g.weightedSq (p.node g p.state) (s.difference g z + g.map A z) +
            p.observationSq g Bstar z) := by
  obtain ⟨c, l, β, qc, Cce, hc, hl, hβ, hβ1, hqc, hCce, hphase, hce⟩ :=
    box_heat_continuous_data.{0, 0, 0} lo hi hpos hW hne hWS
  refine ⟨c, l, β, qc, hc, hl, hβ, hβ1, hqc, hphase, ?_⟩
  let hS := openCoordinateBox_isOpen lo hi
  let B := boundedDirichletOriginalForm hS (Nat.zero_lt_succ d) (openCoordinateBox_isBounded lo hi)
  let hD := box_dirichlet_domain_le_h2 (Nat.zero_lt_succ d) lo hi hpos
  let ρ := interiorSpatialProfile (volume.restrict (openCoordinateBox lo hi)) c
    (zero_le_one.trans hl)
  have hρ : SmoothOnClosure ρ.value (openCoordinateBox lo hi) :=
    interiorCarlemanProfile_smoothOnClosure c l _
  obtain ⟨Creg, _, Cweight, Ccomm, hw, hcomm, hreg, hallowed⟩ :=
    box_analytic_data_uniform (Nat.zero_lt_succ d) lo hi hpos ρ hρ
  dsimp only
  intro Ca Cs Ctime Csuper ε Cnum ha hs hCt hCs hε hCn
  have hcover : max (CarlemanExponents.heat.dStar / 2) (CarlemanExponents.heat.bStar / 2) ≤ 2 := by
    rw [CarlemanExponents.heat_scale_exponents.1, CarlemanExponents.heat_scale_exponents.2.1]
    norm_num
  obtain ⟨k, h0, Δ0, C, hk, hh0, hh1, hΔ, hΔ1, hC, htransfer⟩ :=
    B.heat_scale_uniform (openCoordinateBox_bounded_lipschitz lo hi hpos) hD ρ hρ
      heatDifferentialFamily W hW.measurableSet (Ca + Cs) Creg (1 / 2) Cweight Ccomm β 2
      Ctime Csuper ε Cnum Cce (add_nonneg ha hs) (by norm_num) (zero_le_one.trans hw)
      hcomm.le hβ (by norm_num) hCt hCs hε hCn hCce.le hcover hreg
  let κ := min k ε
  have hκ : 0 < κ := lt_min hk hε
  refine ⟨κ, h0, Δ0, C, hκ, hh0, hh1, hΔ, hΔ1, hC, ?_⟩
  intro h hh hle g w hq hdt hscale
  have hscale' := hscale.trans (mul_le_mul_of_nonneg_right (min_le_left k ε)
    (le_min (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg g.dt_pos.le _)))
  have hx := hscale.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hκ.le)
  have hsmall := scale_monomial_le (p := (1 : ℝ)) (ν := (1 : ℝ)) hh (hle.trans hh1)
    (zero_le_one.trans w.max_ge_one) hκ.le (by norm_num) (by norm_num : (4 / 5 : ℝ) * 1 ≤ 1) hx
  refine ⟨(show h * w.max ≤ κ by simpa only [Real.rpow_one] using hsmall).trans
    (min_le_right k ε), ?_⟩
  intro X Y _ _ _ _ r A b L Bstar state control hstate hcontrol hΓ N
  have horders := heatErrorScales_orders Ca Cs h ha hs hh.le
  have ht := htransfer X X Y r A b L Bstar state state control hstate hstate hcontrol g w
    hq.toRegularity (hallowed w 2) h (heatErrorScales Ca Cs h ha hs hh.le) hh hle hdt
    hscale' horders.1 horders.2 N
    (hce X X Y state state control hstate hstate hcontrol g w hq)
  have hload (s : Orientation) (f z : g.Sequence X) (heq : s.difference g z + g.map A z = f) :=
    ht.1 s f z (heq.trans (funext fun i => (hΓ (f i)).symm))
  exact ⟨hload, fun s z => hload s (s.difference g z + g.map A z) z rfl⟩

end Papers.arxiv_2610_02983.StretchedCartesian
