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

public import Papers.arxiv_2610_02983.Spatial.StretchedHilbertState
public import Papers.arxiv_2610_02983.Transfer.OriginalData
public import Papers.arxiv_2610_02983.Spatial.StretchedPhysicalWeight

/-! The physical stiffness defect on the mass-encoded Hilbert state, including the
two reciprocal weighted norms and the signs that occur in numerical transfer data. -/
public noncomputable section

open Finset MeasureTheory Set
namespace Papers.arxiv_2610_02983.StretchedCartesian

variable {d : ℕ}

namespace TensorGrid

variable (G : TensorGrid d)

/-- The conservative Hilbert stiffness pairing minus the original conforming Dirichlet form. -/
@[expose] def hilbertDefect (hd : 0 < d) : G.HilbertState →ₗ[ℝ] G.HilbertState →ₗ[ℝ] ℝ :=
  (innerₗ G.HilbertState).compl₁₂ G.hilbertOperator LinearMap.id -
    (boundedDirichletOriginalForm (openCoordinateBox_isOpen _ _) hd
      (openCoordinateBox_isBounded _ _)).bilinearForm.compl₁₂
        G.hilbertReconstruction.R G.hilbertReconstruction.R

theorem hilbertDefect_apply (hd : 0 < d) (z v : G.HilbertState) :
    G.hilbertDefect hd z v = inner ℝ (G.hilbertOperator z) v -
      (boundedDirichletOriginalForm (openCoordinateBox_isOpen _ _) hd
        (openCoordinateBox_isBounded _ _)).scalarForm
          (G.hilbertReconstruction.R z) (G.hilbertReconstruction.R v) := rfl

theorem hilbert_stiffness (hd : 0 < d) (z v : G.HilbertState) :
    inner ℝ (G.hilbertOperator z) v =
      (boundedDirichletOriginalForm (openCoordinateBox_isOpen _ _) hd
        (openCoordinateBox_isBounded _ _)).scalarForm
          (G.hilbertReconstruction.R z) (G.hilbertReconstruction.R v) +
            G.hilbertDefect hd z v := by
  rw [G.hilbertDefect_apply]
  abel

theorem hilbertDefect_encode (hd : 0 < d) (f g : CartesianInteriorIndex G.count → ℝ) :
    G.hilbertDefect hd (G.massCoordinates f) (G.massCoordinates g) =
      (∑ i, G.mass (cartesianInteriorLatticeIndex G.count i) * G.conservativeOperator f i * g i) -
        weakGradientPairing (G.reconstructionJet f) (G.reconstructionJet g) := by
  let a := boundedDirichletOriginalForm (S := G.domain) (openCoordinateBox_isOpen _ _) hd
    (openCoordinateBox_isBounded _ _)
  have h (u : CartesianInteriorIndex G.count → ℝ) :
      G.hilbertReconstruction.R (G.massCoordinates u) =
        ⟨G.reconstruction u, G.reconstruction_mem_dirichlet u⟩ :=
    Subtype.ext (G.hilbertReconstruction_RH u)
  have hform := (congrArg₂ a.scalarForm (h f) (h g)).trans (G.reconstruction_scalarForm hd f g)
  have hmass := (congrArg (fun x => inner ℝ x (G.massCoordinates g))
    (G.hilbertOperator_encode f)).trans (G.massCoordinates_inner _ g)
  exact (G.hilbertDefect_apply hd _ _).trans (congrArg₂ (· - ·) hmass hform)

theorem hilbert_reconstruction_weightedNorm (hd : 0 < d) (q : ℝ)
    (σ : BoundedMultiplier (volume.restrict G.domain)) (f : CartesianInteriorIndex G.count → ℝ) :
    let hS : IsOpen G.domain := openCoordinateBox_isOpen _ _
    let a := boundedDirichletOriginalForm hS hd (openCoordinateBox_isBounded _ _)
    conformingWeightedNorm hS (ae_restrict_mem hS.measurableSet) a.sobolev q σ
        (G.hilbertReconstruction.R (G.massCoordinates f)) =
      WeakSobolevJet.weightedNorm q σ (G.reconstructionJet f) := by
  dsimp only
  unfold conformingWeightedNorm
  apply congrArg (WeakSobolevJet.weightedNorm q σ)
  apply WeakSobolevJet.value_injective (openCoordinateBox_isOpen _ _)
    (ae_restrict_mem (openCoordinateBox_isOpen _ _).measurableSet)
  let hS : IsOpen G.domain := openCoordinateBox_isOpen _ _
  let a := boundedDirichletOriginalForm hS hd (openCoordinateBox_isBounded _ _)
  exact (domainSobolevJet_value hS (ae_restrict_mem hS.measurableSet) a.sobolev
    (G.hilbertReconstruction.R (G.massCoordinates f))).trans
    ((G.hilbertReconstruction_RH f).trans (G.reconstructionJet_value f).symm)

end TensorGrid

namespace ChartFamily

/-- A single chart-dependent coefficient bounds the Hilbert stiffness defect by h²
times the two conforming norms, uniformly in the mesh, both signs, time node and shift. -/
theorem hilbert_defect_uniform (F : ChartFamily d) (hd : 0 < d) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ (N : Fin d → ℕ) (h : ℝ), 0 < h →
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      let G := F.grid N
      let hS : IsOpen G.domain := openCoordinateBox_isOpen _ _
      let a := boundedDirichletOriginalForm hS hd (openCoordinateBox_isBounded _ _)
      ∀ (ρ : SpatialProfile (volume.restrict G.domain)),
      (∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain, |ρ.value x - ρ.value y| ≤ L * dist x y) →
      ∀ (w : TimeWeight) (g : TimeGrid), h * w.max ≤ 1 →
      ∀ (τStar : ℝ) (e : Bool) (τ : ℝ), |τ| ≤ τStar →
      ∀ (i : Fin g.steps) (z v : G.HilbertState),
        |G.hilbertDefect hd z v| ≤ C * h^2 *
          conformingWeightedNorm hS (ae_restrict_mem hS.measurableSet) a.sobolev
            (w.q (g.nodeTime i))
            ((ρ.signed e).multiplier w τ (g.nodeTime i)) (G.hilbertReconstruction.R z) *
          conformingWeightedNorm hS (ae_restrict_mem hS.measurableSet) a.sobolev
            (w.q (g.nodeTime i))
            ((ρ.signed e).neg.multiplier w (-τ) (g.nodeTime i)) (G.hilbertReconstruction.R v) := by
  obtain ⟨C, hC, hbound⟩ := F.physical_stiffness_defect hL
  refine ⟨C, hC, ?_⟩
  intro N h hh hu
  dsimp only
  intro ρ hρ w g hmax τStar e τ _ i z v
  let G := F.grid N
  obtain ⟨f, rfl⟩ := G.massCoordinates.surjective z
  obtain ⟨k, rfl⟩ := G.massCoordinates.surjective v
  rw [G.hilbertDefect_encode, G.hilbert_reconstruction_weightedNorm,
    G.hilbert_reconstruction_weightedNorm]
  let η : ℝ := if e then -1 else 1
  have heta : |η| = 1 := by cases e <;> norm_num [η]
  have hσ : ρ.scaled η = ρ.signed e := by
    cases e <;> simp [η, SpatialProfile.signed, SpatialProfile.scaled_one,
      SpatialProfile.scaled_neg_one]
  have hσ' : ρ.scaled (-η) = (ρ.signed e).neg := by
    cases e <;> simp [η, SpatialProfile.signed, SpatialProfile.scaled_one,
      SpatialProfile.scaled_neg_one, SpatialProfile.neg_neg_profile]
  have hnode := (mul_le_mul_of_nonneg_left (w.upper (g.nodeTime i)) hh.le).trans hmax
  have H := hbound N h hh hu ρ hρ w τ (g.nodeTime i) η heta hnode f k
  simp only [G, hσ, hσ', mul_assoc] at H ⊢
  exact H

end ChartFamily

end Papers.arxiv_2610_02983.StretchedCartesian
