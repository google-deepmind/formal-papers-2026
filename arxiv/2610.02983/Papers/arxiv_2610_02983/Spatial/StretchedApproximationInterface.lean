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

public import Papers.arxiv_2610_02983.Spatial.StretchedPhysicalApproximation
public import Papers.arxiv_2610_02983.Spatial.StretchedHilbertState
public import Papers.arxiv_2610_02983.Section4.ApproximationData

/-! Weighted N3 estimates for the physical moment operator from its local approximation. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid

variable {d : ℕ}

/-- For the actual mass-Hilbert reconstruction, cellwise quadratic accuracy on Dirichlet
jets gives the two estimates of the weighted approximation interface. -/
theorem hilbert_approximation_of_local {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) :
    ∃ K > (0 : ℝ), ∀ (G : TensorGrid d) (h : ℝ), 0 < h →
      (∀ j (k : Fin (G.count j)), G.width j (k.val : ℤ) ≤ h) →
      ∀ (ρ : SpatialProfile (volume.restrict G.domain)),
      (∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain,
        |ρ.value x - ρ.value y| ≤ L * dist x y) →
      (∀ u : WeakSobolevJet d 2 (volume.restrict G.domain) G.domain,
        WeakSobolevJet.value u ∈ dirichletSubspace G.domain →
        ∀ i : CartesianCellIndex G.count,
        let e := WeakSobolevJet.truncate (by decide : 1 ≤ 2) u -
          G.reconstructionJet (G.moment (WeakSobolevJet.value u))
        let μ := volume.restrict (G.partition.cell i)
        let P := volume.restrict (G.clippedPatch i.1)
        bochnerL2Norm μ (WeakSobolevJet.value e) + h * bochnerL2Norm μ (WeakSobolevJet.field 1 e) ≤
          C * h ^ 2 * (bochnerL2Norm P (WeakSobolevJet.field 2 u) +
            bochnerL2Norm P (WeakSobolevJet.field 1 u) +
            bochnerL2Norm P (WeakSobolevJet.value u))) →
      ∀ (D : Submodule ℝ (Lp ℝ 2 (volume.restrict G.domain)))
        (hD : D ≤ sobolevSubspace d (2 * 1) (volume.restrict G.domain) G.domain)
        (hDV : D ≤ dirichletSubspace G.domain) (w : TimeWeight) (g : TimeGrid) (τ η : ℝ),
      |η| = 1 → h * w.max ≤ 1 →
      let hS := openCoordinateBox_isOpen (fun j => G.coord j 0)
        (fun j => G.coord j (G.count j))
      Section4.WeightedApproximation hS (ae_restrict_mem hS.measurableSet)
        (dirichletSubspace_sobolev G.domain) hD hDV G.hilbertReconstruction
        g (ρ.scaled η) w τ (K * h) (K * h ^ 2) := by
  obtain ⟨K, hK, hglobal⟩ := physical_patch_approximation (d := d) hL hC
  refine ⟨K + 1, by positivity, ?_⟩
  intro G h hh hup ρ hLip hlocal D hD hDV w g τ η hη hsmall
  let hS : IsOpen G.domain := openCoordinateBox_isOpen _ _
  let hν := ae_restrict_mem (μ := volume) hS.measurableSet
  let hV := dirichletSubspace_sobolev G.domain
  let r := G.hilbertReconstruction
  have point (t : ℝ) :=
    hglobal G h hh hup ρ hLip w τ t η hη
      ((mul_le_mul_of_nonneg_left (w.upper t) hh.le).trans hsmall)
  have bounds (t : ℝ) (v : D) :
      conformingWeightedNorm hS hν hV (w.q t) ((ρ.scaled η).multiplier w τ t)
          (Submodule.inclusion hDV v - r.Q (v : Lp ℝ 2 _)) ≤
        ((K + 1) * h) * conformingParameterNorm hS hν hD (w.q t) ((ρ.scaled η).multiplier w τ t) v ∧
      ((ρ.scaled η).multiplier w τ t).seminorm
          ((v : Lp ℝ 2 _) - r.RH (r.J (v : Lp ℝ 2 _))) ≤
        ((K + 1) * h ^ 2) *
          conformingParameterNorm hS hν hD (w.q t) ((ρ.scaled η).multiplier w τ t) v := by
    let σ := (ρ.scaled η).multiplier w τ t
    let u := domainSobolevJet hS hν hD v
    let e := WeakSobolevJet.truncate (by decide : 1 ≤ 2) u -
      G.reconstructionJet (G.moment (WeakSobolevJet.value u))
    have huv : WeakSobolevJet.value u = (v : Lp ℝ 2 _) := domainSobolevJet_value hS hν hD v
    have hu : WeakSobolevJet.value u ∈ dirichletSubspace G.domain := huv ▸ hDV v.property
    have raw := point t u e (hlocal u hu)
    have val : WeakSobolevJet.value e = (v : Lp ℝ 2 _) - r.RH (r.J (v : Lp ℝ 2 _)) := by
      dsimp only [e]
      rw [map_sub, WeakSobolevJet.truncate_value, G.reconstructionJet_value, huv]
      rw [show r.J (v : Lp ℝ 2 _) = G.massCoordinates (G.moment v) from rfl]
      rw [show r.RH (G.massCoordinates (G.moment v)) = _ from G.hilbertReconstruction_RH _]
    let z := Submodule.inclusion hDV v - r.Q (v : Lp ℝ 2 _)
    have he : e = domainSobolevJet hS hν hV z := by
      apply WeakSobolevJet.value_injective hS hν
      rw [domainSobolevJet_value]
      exact val
    have hn := WeakSobolevJet.weightedNorm_le_parameterNorm (w.nonneg t) σ u
    have enlarge (a : ℝ) (ha : 0 ≤ a) :
        (K * a) * WeakSobolevJet.weightedNorm (w.q t) σ u ≤
          ((K + 1) * a) * WeakSobolevJet.parameterNorm (w.q t) σ u :=
      mul_le_mul (by nlinarith) hn (WeakSobolevJet.weightedNorm_nonneg _ _ _) (by positivity)
    have energy := (congrArg (WeakSobolevJet.weightedNorm (w.q t) σ) he).symm.trans_le raw.2
    exact ⟨energy.trans (enlarge _ hh.le),
      ((congrArg σ.seminorm val).symm.trans_le raw.1).trans (enlarge _ (sq_nonneg h))⟩
  exact ⟨fun t _ v => (bounds t v).1, fun t _ v => (bounds t v).2⟩

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
