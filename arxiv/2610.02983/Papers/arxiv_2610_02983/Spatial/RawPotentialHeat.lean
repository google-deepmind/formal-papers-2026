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

public import Papers.arxiv_2610_02983.Spatial.PeriodicPotentialHeat
public import Papers.arxiv_2610_02983.Section3.OriginalWeights

/-! Periodic heat estimates for raw interval time weights, including their endpoint derivatives. -/

public section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983

private theorem weight_of_intervalClass {g : TimeGrid} {q : ℝ → ℝ} {β qc : ℝ}
    (hq : IntervalQClass q g.period β qc) :
    ∃ w : TimeWeight, EqOn w.q q (Icc 0 g.period) ∧ IntervalQClass w.q g.period β qc := by
  obtain ⟨s, _, hs⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr g.period_pos.le) hq.smooth.continuousOn
  have hb (t : ℝ) (ht : t ∈ Icc 0 g.period) : 1 ≤ q t ∧ q t ≤ q s :=
    ⟨hq.qc_ge_one.trans (hq.lower t ht), hs ht⟩
  let w := TimeWeight.ofInterval g.period_pos q (q s) hb
  have hw : EqOn w.q q (Icc 0 g.period) := fun t ht ↦ TimeWeight.ofInterval_on _ _ _ _ t ht
  have h₁ : EqOn (derivWithin w.q (Icc 0 g.period)) (derivWithin q (Icc 0 g.period))
      (Icc 0 g.period) := fun _ ht ↦ derivWithin_congr hw (hw ht)
  have h₂ : EqOn (derivWithin (derivWithin w.q (Icc 0 g.period)) (Icc 0 g.period))
      (derivWithin (derivWithin q (Icc 0 g.period)) (Icc 0 g.period)) (Icc 0 g.period) :=
    fun _ ht ↦ derivWithin_congr h₁ (h₁ ht)
  have hz : (0 : ℝ) ∈ Icc 0 g.period := ⟨le_rfl, g.period_pos.le⟩
  have he : g.period ∈ Icc 0 g.period := ⟨g.period_pos.le, le_rfl⟩
  refine ⟨w, hw, hq.beta_pos, hq.qc_ge_one, hq.smooth.congr hw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hw ht]
    exact hq.lower t ht
  · intro t ht
    rw [h₁ ht, hw ht]
    exact hq.first_bound t ht
  · intro t ht
    rw [h₂ ht, hw ht]
    exact hq.second_bound t ht
  · rw [hw hz, hw he, hq.endpoint]
  · rw [h₁ hz, h₁ he, hq.first_endpoint]
  · rw [h₂ hz, h₂ he, hq.second_endpoint]

private theorem exp_interval_timeSq_congr {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure Ω} (ρ : SpatialProfile ν)
    (g : TimeGrid) {q q' : ℝ → ℝ} (h : EqOn q q' (Icc 0 g.period))
    (s : ℝ) (u : ℝ → Lp E 2 ν) :
    timeSq g q s (fun t ↦ (ρ.expMultiplier (q t)).seminorm) u =
      timeSq g q' s (fun t ↦ (ρ.expMultiplier (q' t)).seminorm) u := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 g.period) measurableSet_Ioo] with t ht
  simp only [timeDensity, h ⟨ht.1.le, ht.2.le⟩]

private theorem four_terms_interval {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure Ω}
    (ρ : SpatialProfile ν) (g : TimeGrid) {q : ℝ → ℝ} {β qc : ℝ}
    (hq : IntervalQClass q g.period β qc) (C : ℝ)
    (u : ℝ → Lp ℝ 2 ν) (v : ℝ → Lp E 2 ν) (r o : ℝ → Lp ℝ 2 ν)
    (hce : ∀ w : TimeWeight, IntervalQClass w.q g.period β qc →
      timeSq g w.q 3 (fun t ↦ (ρ.expMultiplier (w.q t)).seminorm) u +
      timeSq g w.q 1 (fun t ↦ (ρ.expMultiplier (w.q t)).seminorm) v ≤
        C * (timeSq g w.q 0 (fun t ↦ (ρ.expMultiplier (w.q t)).seminorm) r +
          timeSq g w.q 3 (fun t ↦ (ρ.expMultiplier (w.q t)).seminorm) o)) :
    timeSq g q 3 (fun t ↦ (ρ.expMultiplier (q t)).seminorm) u +
    timeSq g q 1 (fun t ↦ (ρ.expMultiplier (q t)).seminorm) v ≤
      C * (timeSq g q 0 (fun t ↦ (ρ.expMultiplier (q t)).seminorm) r +
        timeSq g q 3 (fun t ↦ (ρ.expMultiplier (q t)).seminorm) o) := by
  obtain ⟨w, heq, hw⟩ := weight_of_intervalClass (g := g) hq
  have h := hce w hw
  simpa only [exp_interval_timeSq_congr ρ g heq] using h

/-- The perturbed periodic Carleman estimate for any time weight given only on the
closed interval with the regularity, derivative and endpoint bounds of the paper. -/
theorem finite_halfspace_positive_potential_interval_heat_CE {d : ℕ} {ι : Type*} [Finite ι]
    (hd : 0 < d)
    (L : ι → SpatialCoordinates d →L[ℝ] ℝ) (a : ι → ℝ)
    (hSbdd : Bornology.IsBounded {x | ∀ i, a i < L i x})
    {W : Set (SpatialCoordinates d)} (hW : IsOpen W) (hne : W.Nonempty)
    (hWS : W ⊆ {x | ∀ i, a i < L i x})
    (b : BoundedMultiplier (volume.restrict {x | ∀ i, a i < L i x}))
    (hb : ∀ᵐ x ∂volume.restrict {x | ∀ i, a i < L i x}, 0 ≤ b.value x) :
    ∃ (c : SpatialCoordinates d) (l β qc C : ℝ), c ∈ W ∧ ∃ hl : 1 ≤ l,
      0 < β ∧ β ≤ 1 ∧ 1 ≤ qc ∧ 0 < C ∧
      (∀ x, -2 < interiorCarlemanProfile c l x ∧ interiorCarlemanProfile c l x ≤ -1) ∧
      let S := {x | ∀ i, a i < L i x}
      let hS := finite_halfspace_isOpen L a
      let Q := dirichletPositivePotential hS hd hSbdd b hb
      let ρ := interiorSpatialProfile (volume.restrict S) c (zero_le_one.trans hl)
      ∀ (g : TimeGrid) (q : ℝ → ℝ), IntervalQClass q g.period β qc →
        ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ U : PeriodicWeakTrajectory g Q.domain Q.operator,
        timeSq g q 3 (fun t ↦ (ρ.expMultiplier (q t)).seminorm) U.value +
          timeSq g q 1 (fun t ↦ (ρ.expMultiplier (q t)).seminorm)
            (fun t ↦ WeakSobolevJet.field 1 (dirichletDomainJet hS hd hSbdd
              ((dirichletUnperturbedTrajectory hS hd hSbdd b hb U).domainValue t))) ≤
        C * (timeSq g q 0 (fun t ↦ (ρ.expMultiplier (q t)).seminorm)
          (fun t ↦ ε • U.derivative t + Q.operator (U.domainValue t)) +
          timeSq g q 3 (fun t ↦ (ρ.expMultiplier (q t)).seminorm)
            (fun t ↦ (BoundedMultiplier.cutoff W hW.measurableSet).map (U.value t))) := by
  have bound := finite_halfspace_positive_potential_heat_CE hd L a hSbdd hW hne hWS b hb
  refine bound.imp fun c hs ↦ ?_
  refine hs.imp fun l hs ↦ ?_
  refine hs.imp fun β hs ↦ ?_
  refine hs.imp fun qc hs ↦ ?_
  refine hs.imp fun C hs ↦ ?_
  obtain ⟨hc, hl, hβ, hβ₁, hqc, hC, hprofile, hce⟩ := hs
  refine ⟨hc, hl, hβ, hβ₁, hqc, hC, hprofile, ?_⟩
  dsimp only
  intro g q hq ε hε U
  let S := {x | ∀ i, a i < L i x}
  let hS := finite_halfspace_isOpen L a
  let Q := dirichletPositivePotential hS hd hSbdd b hb
  let ρ := interiorSpatialProfile (volume.restrict S) c (zero_le_one.trans hl)
  apply four_terms_interval ρ g hq C U.value
    (fun t ↦ WeakSobolevJet.field 1 (dirichletDomainJet hS hd hSbdd
      ((dirichletUnperturbedTrajectory hS hd hSbdd b hb U).domainValue t)))
    (fun t ↦ ε • U.derivative t + Q.operator (U.domainValue t))
    (fun t ↦ (BoundedMultiplier.cutoff W hW.measurableSet).map (U.value t))
  exact fun w hw ↦ hce g w hw ε hε U

end Papers.arxiv_2610_02983
