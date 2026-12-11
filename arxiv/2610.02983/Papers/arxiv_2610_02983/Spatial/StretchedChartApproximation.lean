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

public import Papers.arxiv_2610_02983.Spatial.StretchedApproximationInterface
public import Papers.arxiv_2610_02983.Spatial.StretchedRefinement
public import Papers.arxiv_2610_02983.Spatial.StretchedLocalProjectionError

/-! The original N3 weighted approximation interface for physical mass-normalized moments. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily

variable {d : ℕ}

/-- On the physical chart meshes, the actual mass-normalized projection has order one in
the weighted energy norm and order two in weighted L² on the Dirichlet operator domain. -/
theorem physical_weighted_approximation (F : ChartFamily (d + 1)) {γ L : ℝ}
    (hγ : 0 < γ) (hL : 0 ≤ L) :
    ∃ C > (0 : ℝ), ∀ (N : Fin (d + 1) → ℕ), (∀ j, 0 < N j) →
      (∀ j k, (N j : ℝ) ≤ γ * N k) →
      let G := F.grid N
      let h := F.meshSize N
      ∀ (ρ : SpatialProfile (volume.restrict G.domain)),
      (∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain,
        |ρ.value x - ρ.value y| ≤ L * dist x y) →
      ∀ (D : Submodule ℝ (Lp ℝ 2 (volume.restrict G.domain)))
        (hD : D ≤ sobolevSubspace (d + 1) (2 * 1) (volume.restrict G.domain) G.domain)
        (hDV : D ≤ dirichletSubspace G.domain) (w : TimeWeight) (g : TimeGrid) (τ η : ℝ),
      |η| = 1 → h * w.max ≤ 1 →
      let hS := openCoordinateBox_isOpen (fun j => G.coord j 0)
        (fun j => G.coord j (G.count j))
      Section4.WeightedApproximation hS (ae_restrict_mem hS.measurableSet)
        (dirichletSubspace_sobolev G.domain) hD hDV G.hilbertReconstruction
        g (ρ.scaled η) w τ (C * h) (C * h ^ 2) := by
  obtain ⟨κ, hκ, lower⟩ := F.physical_step_comparability hγ
  let A := max κ 1
  have hA : 1 ≤ A := le_max_right _ _
  obtain ⟨C, hC, localBound⟩ := F.physical_local_projection_error hA
  obtain ⟨K, hK, globalBound⟩ :=
    TensorGrid.hilbert_approximation_of_local (d := d + 1) hL hC.le
  refine ⟨K, hK, ?_⟩
  intro N hN hratio G h ρ hLip D hD hDV w g τ η hη hsmall
  have hh : 0 < h := F.meshSize_pos (by omega) N hN
  have hh1 : h ≤ 1 := calc
    h = h * 1 := (mul_one _).symm
    _ ≤ h * w.max := mul_le_mul_of_nonneg_left ((w.lower 0).trans (w.upper 0)) hh.le
    _ ≤ 1 := hsmall
  have lo (j : Fin (d + 1)) (k : Fin (N j)) :
      h / A ≤ step (F.coord j) (N j) k.val :=
    (div_le_div_of_nonneg_left hh.le hκ (le_max_left _ _)).trans (lower N hN hratio j k)
  have up (j : Fin (d + 1)) (k : Fin (N j)) :
      step (F.coord j) (N j) k.val ≤ h := F.step_le_meshSize N j k
  refine globalBound G h hh (fun j k => (F.width_nat N j k.val).trans_le (up j k)) ρ hLip
    ?_ D hD hDV w g τ η hη hsmall
  intro u hu i
  simpa only [TensorGrid.elementSize, TensorGrid.projectionError, WeakSobolevJet.truncate_value]
    using localBound N i h hh hh1 lo up u hu
end Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily
