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

public import Papers.arxiv_2610_02983.Spatial.HeatPotentialAbsorption
public import Papers.arxiv_2610_02983.Spatial.PotentialTrajectory

/-! The continuous periodic heat estimate with a bounded nonnegative potential. -/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983

variable {d : ℕ} {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hd : 0 < d)
  (hSbdd : Bornology.IsBounded S) (b : BoundedMultiplier (volume.restrict S))
  (hb : ∀ᵐ x ∂volume.restrict S, 0 ≤ b.value x)

local notation "A" => OriginalForm.model (boundedDirichletOriginalForm hS hd hSbdd)
local notation "Q" => dirichletPositivePotential hS hd hSbdd b hb

/-- The same periodic trajectory evaluated by the unperturbed Dirichlet operator. -/
@[expose] def dirichletUnperturbedTrajectory {g : TimeGrid}
    (U : PeriodicWeakTrajectory g (Q).domain (Q).operator) :
    PeriodicWeakTrajectory g (A).domain (A).operator :=
  (A).unperturbedTrajectory b.continuousLinearMap
    (fun u v ↦ (b.inner_map_left u v).trans (real_inner_comm _ _)) (b.map_inner_nonnegative hb) U

end Papers.arxiv_2610_02983

namespace Papers.arxiv_2610_02983

variable {Ω V : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem actual_potential_residual (A Q : CoerciveForm (Lp ℝ 2 ν) V)
    (b : BoundedMultiplier ν) {g : TimeGrid} (w : TimeWeight)
    (ρ : SpatialProfile ν) (ε C G O : ℝ)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hO : 0 ≤ O)
    (hqm : AEStronglyMeasurable w.q g.timeMeasure)
    (hmin : ∀ᵐ t ∂g.timeMeasure, 4 * C * b.bound ^ 2 ≤ (w.q t) ^ 3)
    (U : PeriodicWeakTrajectory g Q.domain Q.operator)
    (hAU : MemLp (fun t ↦ A.operator (domainRepresentative A.domain U.value t)) 2 g.timeMeasure)
    (haction : ∀ t, A.operator (domainRepresentative A.domain U.value t) =
      Q.operator (U.domainValue t) - b.map (U.domainValue t : Lp ℝ 2 ν))
    (hce : timeSq g w.q 3 (fun t ↦ (ρ.expMultiplier (w.q t)).seminorm) U.value + G ≤
      C * (timeSq g w.q 0 (fun t ↦ (ρ.expMultiplier (w.q t)).seminorm)
        (fun t ↦ ε • U.derivative t + A.operator (domainRepresentative A.domain U.value t)) + O)) :
    timeSq g w.q 3 (fun t ↦ (ρ.expMultiplier (w.q t)).seminorm) U.value + G ≤
      4 * C * (timeSq g w.q 0 (fun t ↦ (ρ.expMultiplier (w.q t)).seminorm)
        (fun t ↦ ε • U.derivative t + Q.operator (U.domainValue t)) + O) := by
  let R := fun t ↦ ε • U.derivative t + A.operator (domainRepresentative A.domain U.value t)
  have hm : MemLp R 2 g.timeMeasure := (U.derivative_L2.const_smul ε).add hAU
  have ep : (fun t ↦ (ρ.multiplier w 0 t).seminorm (E := ℝ)) =
      fun t ↦ (ρ.expMultiplier (w.q t)).seminorm := by
    funext t
    ext u
    exact ρ.zero_multiplier_seminorm_eq_exp w t u
  rw [← ep] at hce ⊢
  have bound := heat_potential_cube_absorb hC hG hO g w ρ b hqm hmin U.value R U.value_L2 hm hce
  have eqres : (fun t ↦ R t + b.map (U.value t)) =ᵐ[g.timeMeasure]
      (fun t ↦ ε • U.derivative t + Q.operator (U.domainValue t)) := by
    filter_upwards [U.domainValue_ae] with t ht
    dsimp only [R]
    rw [haction, ht, add_assoc, sub_add_cancel]
  rwa [timeSq_congr_ae g w.q 0 _ eqres] at bound

end Papers.arxiv_2610_02983

namespace Papers.arxiv_2610_02983

/-- The finite-halfspace periodic heat estimate for the actual Dirichlet operator plus a
nonnegative bounded spatial potential. The state, gradient and observation powers are
still three, one and three. The time-weight threshold also depends on the potential bound. -/
theorem finite_halfspace_positive_potential_heat_CE {d : ℕ} {ι : Type*} [Finite ι] (hd : 0 < d)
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
      ∀ (g : TimeGrid) (w : TimeWeight), IntervalQClass w.q g.period β qc →
        ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ U : PeriodicWeakTrajectory g Q.domain Q.operator,
        timeSq g w.q 3 (fun t ↦ (ρ.expMultiplier (w.q t)).seminorm) U.value +
          timeSq g w.q 1 (fun t ↦ (ρ.expMultiplier (w.q t)).seminorm)
            (fun t ↦ WeakSobolevJet.field 1 (dirichletDomainJet hS hd hSbdd
              ((dirichletUnperturbedTrajectory hS hd hSbdd b hb U).domainValue t))) ≤
        C * (timeSq g w.q 0 (fun t ↦ (ρ.expMultiplier (w.q t)).seminorm)
          (fun t ↦ ε • U.derivative t + Q.operator (U.domainValue t)) +
          timeSq g w.q 3 (fun t ↦ (ρ.expMultiplier (w.q t)).seminorm)
            (fun t ↦ (BoundedMultiplier.cutoff W hW.measurableSet).map (U.value t))) := by
  have original := finite_halfspace_original_weak_C2_heat_both_signs hd L a hSbdd hW hne hWS
  refine original.imp fun c hs ↦ ?_
  refine hs.imp fun l hs ↦ ?_
  refine hs.imp fun β hs ↦ ?_
  refine hs.elim fun qc hs ↦ ?_
  refine hs.elim fun C hs ↦ ?_
  obtain ⟨hc, hl, hβ, hβ₁, hqc, hC, hprofile, hce⟩ := hs
  refine ⟨max qc (1 + 4 * C * b.bound ^ 2), 4 * C, hc, hl, hβ, hβ₁,
    hqc.trans (le_max_left _ _), by positivity, hprofile, ?_⟩
  dsimp only
  intro g w hq ε hε U
  let hS := finite_halfspace_isOpen L a
  let ρ := interiorSpatialProfile (volume.restrict {x | ∀ i, a i < L i x}) c (zero_le_one.trans hl)
  have hmin : ∀ᵐ t ∂g.timeMeasure, 4 * C * b.bound ^ 2 ≤ (w.q t) ^ 3 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 g.period) measurableSet_Ioo] with t ht
    exact heat_potential_cube_threshold hC.le
      ((le_max_right _ _).trans (hq.lower t ⟨ht.1.le, ht.2.le⟩))
  have orig := hce g w.q hq.smooth hq.endpoint hq.first_endpoint hq.second_endpoint
    (fun t ht ↦ (le_max_left _ _).trans (hq.lower t ht)) hq.first_bound hq.second_bound ε hε
    (dirichletUnperturbedTrajectory hS hd hSbdd b hb U)
  let A := (boundedDirichletOriginalForm hS hd hSbdd).model
  let Q := dirichletPositivePotential hS hd hSbdd b hb
  have haction (t : ℝ) :
      A.operator (domainRepresentative A.domain U.value t) =
        Q.operator (U.domainValue t) - b.map (U.domainValue t :
          Lp ℝ 2 (volume.restrict {x | ∀ i, a i < L i x})) :=
    A.originalOperator_periodic b.continuousLinearMap
      (fun u v ↦ (b.inner_map_left u v).trans (real_inner_comm _ _))
      (b.map_inner_nonnegative hb) U t
  apply actual_potential_residual A Q b w ρ ε C _ _ hC.le
    (timeSq_nonneg g w.q w.nonneg _ _ _) (timeSq_nonneg g w.q w.nonneg _ _ _)
    (hq.toRegularity (w := w) (g := g)).aestronglyMeasurable hmin U
    (dirichletUnperturbedTrajectory hS hd hSbdd b hb U).operator_L2 haction orig

end Papers.arxiv_2610_02983
