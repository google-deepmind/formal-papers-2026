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

public import Papers.arxiv_2610_02983.Spatial.StretchedNumericalInterfaces
public import Papers.arxiv_2610_02983.Spatial.StretchedChartApproximation
public import Papers.arxiv_2610_02983.Spatial.StretchedHilbertWeightedTest
public import Papers.arxiv_2610_02983.Transfer.StretchedChartHeat

/-! Uniform numerical data for the conservative heat equation on a fixed stretched box. -/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily

variable {d : ℕ} (F : ChartFamily (d + 1))

/-- The positive chart radius and all numerical constants precede the discretization.
The reconstruction, moment adjoint, nodal operator and regional observation are those
of the physical stretched grid, with its quadratic stiffness defect. -/
theorem physical_numerical_data {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (ρ : SpatialProfile (volume.restrict F.physicalBox))
    (hρ : ContDiffOn ℝ 2 ρ.value (closure F.physicalBox))
    (W ω : Set (SpatialCoordinates (d + 1))) (hW : MeasurableSet W)
    (hcompact : IsCompact (closure W)) (hω : IsOpen ω) (hinc : closure W ⊆ ω) :
    ∃ ε > (0 : ℝ), ∃ (Ca Cs : ℝ) (ha : 0 ≤ Ca) (hs : 0 ≤ Cs),
      ∃ Ctime > (0 : ℝ), ∃ Csuper > (0 : ℝ), ∃ Cnum ≥ (1 : ℝ),
      ∀ (N : Fin (d + 1) → ℕ) (hN : ∀ j, 0 < N j), (∀ j k, (N j : ℝ) ≤ γ * N k) →
      let G := F.grid N
      let e := F.grid_domain N hN
      let h := F.meshSize N
      let hh := F.meshSize_pos (Nat.succ_pos d) N hN
      let hS := openCoordinateBox_isOpen (fun j => F.coord j 0) (fun j => F.coord j 1)
      let hb := openCoordinateBox_isBounded (fun j => F.coord j 0) (fun j => F.coord j 1)
      let hd := Nat.succ_pos d
      let a := boundedDirichletOriginalForm (openCoordinateBox_isOpen _ _) hd
        (openCoordinateBox_isBounded _ _)
      ∀ (g : TimeGrid) (w : TimeWeight), TimeWeightRegularity w g β → h * w.max ≤ ε →
      let p := G.heatGeometryOn hS ρ w W ω hW
      Nonempty (Section5.NumericalData a
        (G.domainBoundOnGrid e hS hb hd (F.physicalBox_domain_le_h2 hd))
        G.hilbertReconstruction G.hilbertOperator (G.hilbertDefect hd) G.hilbertLoadInterface
        (G.hilbertObserve ω) g w (G.profileOnGrid e ρ) W hW p.state p.load p.control
        2 Ctime Csuper Cnum h (heatErrorScales Ca Cs h ha hs hh.le)) := by
  obtain ⟨K, hK⟩ := hρ.exists_lipschitzOnWith (by norm_num)
    (openCoordinateBox_convex _ _).closure (openCoordinateBox_isBounded _ _).isCompact_closure
  have hd := Nat.succ_pos d
  obtain ⟨ε₁, hε₁, hε₁', Cs, hs, Cnum, hCnum, assemble⟩ :=
    F.hilbert_data_of_sobolev_estimates hd K.property W ω hW hcompact hω hinc
  obtain ⟨Ca, hCa, approx⟩ := F.physical_weighted_approximation hγ K.property
  obtain ⟨ε₂, hε₂, _, Ctime, hCt, Csuper, hCs, tests⟩ :=
    F.hilbert_weighted_test hd hγ hβ (by norm_num : (0 : ℝ) ≤ 2) ρ hρ
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, Ca, Cs, hCa.le, hs, Ctime, hCt, Csuper, hCs,
    Cnum, hCnum, ?_⟩
  intro N hN hratio G e h hh hS hb _ a g w hw hsmall p
  let ρg := G.profileOnGrid e ρ
  let hD := G.domainBoundOnGrid e hS hb hd (F.physicalBox_domain_le_h2 hd)
  have hlip : ∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain,
      |ρg.value x - ρg.value y| ≤ (K : ℝ) * dist x y := by
    intro x hx y hy
    rw [e] at hx hy
    simpa only [ρg, TensorGrid.profileOnGrid_value, Real.dist_eq] using hK.dist_le_mul x hx y hy
  have hs₁ := hsmall.trans (min_le_left ε₁ ε₂)
  have hs₂ := hsmall.trans (min_le_right ε₁ ε₂)
  have hu (j : Fin (d + 1)) (k : Fin (N j)) := F.step_le_meshSize N j k
  have est := assemble N h hh hu hD ρg hlip g w hs₁ 2 Ctime Csuper Ca hCa.le
  have hwa (s : Bool) (τ : ℝ) (_ : |τ| ≤ 2) :
      Section4.WeightedApproximation (openCoordinateBox_isOpen _ _)
        (ae_restrict_mem (openCoordinateBox_isOpen _ _).measurableSet)
        (dirichletSubspace_sobolev G.domain) hD a.domain_le G.hilbertReconstruction
        g (ρg.signed s) w τ (Ca * h) (Ca * h ^ 2) := by
    have H := approx N hN hratio ρg hlip a.model.domain hD a.domain_le w g τ
    cases s
    · simpa only [SpatialProfile.scaled_one, SpatialProfile.signed, Bool.false_eq_true, ite_false]
        using H 1 (by norm_num) (hs₁.trans hε₁')
    · simpa only [SpatialProfile.scaled_neg_one, SpatialProfile.signed, ite_true]
        using H (-1) (by norm_num) (hs₁.trans hε₁')
  have built := est hwa (tests N hN hratio w g hw hs₂)
  have hweight (t : ℝ) : (ρg.multiplier w 0 t).value = (ρ.multiplier w 0 t).value := by
    funext x
    simp only [ρg, SpatialProfile.multiplier, TensorGrid.profileOnGrid_value]
  dsimp only [p, TensorGrid.heatGeometryOn, sobolevGeometry]
  simp only [hweight] at built
  exact built

end Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily
