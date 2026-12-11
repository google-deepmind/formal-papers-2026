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

public import Papers.arxiv_2610_02983.Spatial.StretchedHilbertBounds
public import Papers.arxiv_2610_02983.Spatial.StretchedHilbertDefect
public import Papers.arxiv_2610_02983.Transfer.StretchedHeatScale
public import Papers.arxiv_2610_02983.Transfer.OriginalData

/-! Assembly of the physical stiffness, mass, observation and right-inverse bounds
with weighted approximation and weighted tests on the same stretched grid. -/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily

variable {d : ℕ}

/-- The actual mass and stiffness estimates leave only the two Sobolev estimates
to supply on an individual grid. The observation and stiffness constants are uniform. -/
theorem hilbert_data_of_sobolev_estimates (F : ChartFamily d) (hd : 0 < d) {L : ℝ}
    (hL : 0 ≤ L) (W ω : Set (SpatialCoordinates d)) (hW : MeasurableSet W)
    (hcompact : IsCompact (closure W)) (hω : IsOpen ω) (hinc : closure W ⊆ ω) :
    ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ∃ (Cs : ℝ) (hs : 0 ≤ Cs), ∃ Cnum ≥ (1 : ℝ),
      ∀ (N : Fin d → ℕ) (h : ℝ) (hh : 0 < h),
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      let G := F.grid N
      let hS : IsOpen G.domain := openCoordinateBox_isOpen _ _
      let B := boundedDirichletOriginalForm hS hd (openCoordinateBox_isBounded _ _)
      ∀ (hD : B.model.domain ≤ sobolevSubspace d (2 * 1) (volume.restrict G.domain) G.domain)
        (ρ : SpatialProfile (volume.restrict G.domain)),
      (∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain, |ρ.value x - ρ.value y| ≤ L * dist x y) →
      ∀ (g : TimeGrid) (w : TimeWeight), h * w.max ≤ ε →
      ∀ (τStar Ctime Csuper Ca : ℝ) (ha : 0 ≤ Ca),
      (∀ (e : Bool) (τ : ℝ), |τ| ≤ τStar →
        Section4.WeightedApproximation hS (ae_restrict_mem hS.measurableSet)
          B.sobolev hD B.domain_le G.hilbertReconstruction g (ρ.signed e) w τ
          (Ca * h) (Ca * h ^ 2)) →
      (∀ (e : Bool) (τ : ℝ), |τ| ≤ τStar → Nonempty (Section4.WeightedTest hS
        (ae_restrict_mem hS.measurableSet) B.sobolev G.hilbertReconstruction g (ρ.signed e)
        w τ Ctime Csuper h)) →
      let state := fun t => G.hilbertStateSeminorm (ρ.multiplier w 0 t).value
      let control := fun t => G.hilbertControlSeminorm ω (ρ.multiplier w 0 t).value
      Nonempty (Section5.NumericalData B hD G.hilbertReconstruction G.hilbertOperator
        (G.hilbertDefect hd) G.hilbertLoadInterface (G.hilbertObserve ω) g w ρ W hW
        state state control τStar Ctime Csuper Cnum h (heatErrorScales Ca Cs h ha hs hh.le)) := by
  obtain ⟨h₀, hobs, Cnum, hnum, bounds⟩ := F.hilbert_numerical_bounds hL W ω hW hcompact hω hinc
  obtain ⟨Cs, hs, defect⟩ := F.hilbert_defect_uniform hd hL
  refine ⟨min h₀ 1, lt_min hobs zero_lt_one, min_le_right _ _, Cs, hs, Cnum, hnum, ?_⟩
  intro N h hh hmesh G hS B hD ρ hLip g w hsmall τStar Ctime Csuper Ca ha happ htest
  have h₁ := hsmall.trans (min_le_right _ _)
  have hmesh₀ : h ≤ h₀ := calc
    h = h * 1 := (mul_one _).symm
    _ ≤ h * w.max := mul_le_mul_of_nonneg_left w.max_ge_one hh.le
    _ ≤ h₀ := hsmall.trans (min_le_left _ _)
  have hb (i : Fin g.steps) := bounds N h hh hmesh₀ hmesh ρ hLip w (g.nodeTime i)
    ((mul_le_mul_of_nonneg_left (w.upper _) hh.le).trans h₁)
  exact ⟨{
    stiffness := G.hilbert_stiffness hd
    approximation := happ
    test := fun e τ hτ => Classical.choice (htest e τ hτ)
    defect := defect N h hh hmesh ρ hLip w g h₁ τStar
    reconstruction_upper := fun i z => (hb i z).1
    reconstruction_lower := fun i z => (hb i z).2.1
    lift_bound := fun i z => (hb i z).2.2.1
    observation_bound := fun i z => (hb i z).2.2.2 }⟩

end Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily
