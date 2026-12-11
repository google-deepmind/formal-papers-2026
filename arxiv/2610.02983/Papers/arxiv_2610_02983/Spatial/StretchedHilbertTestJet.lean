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

public import Papers.arxiv_2610_02983.Spatial.StretchedHilbertDefect
public import Papers.arxiv_2610_02983.Spatial.StretchedHilbertTest

/-! The reconstructed Hilbert test residual represents precisely the physical weak jet. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid

variable {d : ℕ} (G : TensorGrid d)

/-- A physical weak residual jet gives the conforming weighted norm of the doubly
weighted reconstruction error with exactly the same zeroth field. -/
theorem hilbert_test_residual_norm (hd : 0 < d) (σ ξ : BoundedMultiplier (volume.restrict G.domain))
    (q : ℝ) (f : CartesianInteriorIndex G.count → ℝ)
    (J : WeakSobolevJet d 1 (volume.restrict G.domain) G.domain)
    (hJ : WeakSobolevJet.value J = G.reconstruction (G.diagonalTest σ.value f) -
      (σ.mul σ).map (G.reconstruction f))
    (hw : ∀ v : dirichletSubspace G.domain, σ.map (v : Lp ℝ 2 (volume.restrict G.domain)) ∈
      dirichletSubspace G.domain) :
    let hS : IsOpen G.domain := openCoordinateBox_isOpen _ _
    let a := boundedDirichletOriginalForm hS hd (openCoordinateBox_isBounded _ _)
    conformingWeightedNorm hS (ae_restrict_mem hS.measurableSet) a.sobolev q ξ
      (G.hilbertReconstruction.R (G.massCoordinates (G.diagonalTest σ.value f)) -
        conformingWeight σ hw (conformingWeight σ hw (G.hilbertReconstruction.R
          (G.massCoordinates f)))) = WeakSobolevJet.weightedNorm q ξ J := by
  intro hS a
  unfold conformingWeightedNorm
  apply congrArg (WeakSobolevJet.weightedNorm q ξ)
  apply WeakSobolevJet.value_injective hS (ae_restrict_mem hS.measurableSet)
  refine (domainSobolevJet_value hS (ae_restrict_mem hS.measurableSet) a.sobolev _).trans ?_
  rw [hJ, BoundedMultiplier.mul_map]
  change G.hilbertReconstruction.RH (G.massCoordinates (G.diagonalTest σ.value f)) -
      σ.map (σ.map (G.hilbertReconstruction.RH (G.massCoordinates f))) = _
  rw [G.hilbertReconstruction_RH, G.hilbertReconstruction_RH]

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
