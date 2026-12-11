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

public import Papers.arxiv_2610_02983.Spatial.StretchedTestGeometry
public import Papers.arxiv_2610_02983.Weights.PrescribedNodalSuperapproximation
public import Papers.arxiv_2610_02983.Spatial.NodalWeightedTest
public import Papers.arxiv_2610_02983.Spatial.LocalWeightedNorm

/-! Spatial superapproximation for the actual diagonal nodal test on a stretched grid. -/
public noncomputable section

open MeasureTheory Finset Set
namespace Papers.arxiv_2610_02983.StretchedCartesian
variable {d : ℕ}
namespace TensorGrid
variable (G : TensorGrid d)

/-- The prescribed squared-multiplier test on physical interior nodes. -/
@[expose] def diagonalTest (w : SpatialCoordinates d → ℝ) :
    (CartesianInteriorIndex G.count → ℝ) →ₗ[ℝ] (CartesianInteriorIndex G.count → ℝ) where
  toFun f i := (w (G.node (cartesianInteriorLatticeIndex G.count i)))^2 * f i
  map_add' f g := funext fun i => mul_add _ (f i) (g i)
  map_smul' c f := funext fun i => mul_left_comm _ c (f i)

private theorem test_pointValues (w : SpatialCoordinates d → ℝ)
    (f : CartesianInteriorIndex G.count → ℝ) (x : SpatialCoordinates d) :
    G.pointValues (G.diagonalTest w f) x = w x^2 * G.pointValues f x := by
  classical
  rw [pointValues, pointValues, mul_sum]
  apply sum_congr rfl
  intro i _
  split_ifs with hi
  · change w _ ^ 2 * f i = _
    rw [hi]
  · exact (mul_zero _).symm

/-- The signed weak residual of the diagonal test has the Section 2 H¹ bound.
The constants precede all meshes on this fixed domain and all allowed weights. -/
theorem physical_test_residual {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hc : Convex ℝ S)
    (hcompact : IsCompact (closure S)) (ρ : SpatialProfile (volume.restrict S))
    (hρ : ContDiffOn ℝ 2 ρ.value (closure S)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ (G : TensorGrid d) (hdom : G.domain = S) (h : ℝ), 0 < h →
      (∀ j (k : Fin (G.count j)), h/κ ≤ G.width j (k.val : ℤ)) →
      (∀ j (k : Fin (G.count j)), G.width j (k.val : ℤ) ≤ h) →
      ∀ (w : TimeWeight) (τ t η : ℝ), |η| = 1 → h*w.q t ≤ ε →
      ∀ f : CartesianInteriorIndex G.count → ℝ,
      ∃ e : WeakSobolevJet d 1 (volume.restrict G.domain) G.domain,
        let σ := (((ρ.scaled η).multiplier w τ t).onSubdomain hdom.le)
        let ξ := (((ρ.scaled (-η)).multiplier w (-τ) t).onSubdomain hdom.le)
        WeakSobolevJet.value e =
          G.reconstruction (G.diagonalTest σ.value f) - (σ.mul σ).map (G.reconstruction f) ∧
        WeakSobolevJet.weightedNorm (w.q t) ξ e ≤ C*h*w.max *
          WeakSobolevJet.weightedNorm (w.q t) σ (G.reconstructionJet f) := by
  let : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa using (hcompact.isBounded.subset subset_closure).measure_lt_top (μ := volume)⟩
  obtain ⟨K,hK,HB⟩ := uniform_inballs (d := d) κ hκ
  obtain ⟨C,hC,HS⟩ := allowed_prescribed_nodal_superapproximation hS hc hcompact ρ hρ hK.le
  refine ⟨1/(d+1:ℝ), by positivity, C*(d+1), by positivity, ?_⟩
  intro G hdom h hh hlo hup w τ t η hη hsmall f
  subst S
  let σ := (ρ.scaled η).multiplier w τ t
  let ξ := (ρ.scaled (-η)).multiplier w (-τ) t
  let M := G.partition
  let u := G.reconstructionJet f
  have hD := G.maxDiameter_bound h hh hup
  have hq : M.maxDiameter*w.q t ≤ 1 := by
    calc
      _ ≤ ((d+1:ℝ)*h)*w.q t := mul_le_mul_of_nonneg_right hD (w.nonneg t)
      _ = (d+1:ℝ)*(h*w.q t) := by ring
      _ ≤ (d+1:ℝ)*(1/(d+1:ℝ)) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = 1 := by field_simp
  obtain ⟨a,r,hr,hball,hshape⟩ := HB G h hh hlo hup
  have hu : WeakSobolevJet.value u ∈ M.conformingSpace (dirichletSubspace G.domain) := by
    rw [show WeakSobolevJet.value u = _ from G.reconstructionJet_value f]
    exact ⟨M.nodalLp_piecewise_affine hS.measurableSet G.partition_faceMatching (G.pointValues f),
      G.reconstruction_mem_dirichlet f⟩
  have hf : WeakSobolevJet.value u =
      M.nodalLp hS.measurableSet G.partition_faceMatching (G.pointValues f) :=
    G.reconstructionJet_value f
  obtain ⟨e,he,hn⟩ := HS M G.partition_faceMatching G.partition_boundaryFitted w τ t η hη hq a
    (fun _ => r) (fun _ => hr) hball hshape u (G.pointValues f) hu hf
  have hid : M.nodalLp hS.measurableSet G.partition_faceMatching
      (fun x => (σ.mul σ).value x * G.pointValues f x) =
      G.reconstruction (G.diagonalTest σ.value f) := by
    change M.nodalLp _ _ _ = M.nodalLp _ _ _
    congr 1
    funext x
    rw [G.test_pointValues]
    simp only [BoundedMultiplier.mul, sq]
  refine ⟨e, ?_, ?_⟩
  · change WeakSobolevJet.value e = G.reconstruction (G.diagonalTest σ.value f) -
        (σ.mul σ).map (G.reconstruction f)
    exact he.trans (congrArg₂ (·-·) hid (congrArg (σ.mul σ).map (G.reconstructionJet_value f)))
  · change WeakSobolevJet.weightedNorm (w.q t) ξ e ≤
      C*(d+1:ℝ)*h*w.max * WeakSobolevJet.weightedNorm (w.q t) σ u
    calc
      _ ≤ C*M.maxDiameter*w.max*WeakSobolevJet.weightedNorm (w.q t) σ u := hn
      _ ≤ C*((d+1:ℝ)*h)*w.max*WeakSobolevJet.weightedNorm (w.q t) σ u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hD hC.le) ((w.nonneg t).trans (w.upper t)))
          (WeakSobolevJet.weightedNorm_nonneg _ _ _)
      _ = _ := by ring

end TensorGrid
namespace ChartFamily
variable (F : ChartFamily d)

/-- The physical superapproximation bound for fixed smooth charts and comparable counts,
with h computed as the largest actual cell width. -/
theorem chart_test_residual (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ)
    (ρ : SpatialProfile (volume.restrict
      (openCoordinateBox (fun j => F.coord j 0) (fun j => F.coord j 1))))
    (hρ : ContDiffOn ℝ 2 ρ.value (closure
      (openCoordinateBox (fun j => F.coord j 0) (fun j => F.coord j 1)))) :
    ∃ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ (N : Fin d → ℕ) (hN : ∀ j, 0 < N j),
      (∀ j k, (N j:ℝ) ≤ γ*N k) →
      let G := F.grid N
      let h := F.meshSize N
      ∀ (w : TimeWeight) (τ t η : ℝ), |η| = 1 → h*w.q t ≤ ε →
      ∀ f : CartesianInteriorIndex N → ℝ,
      ∃ e : WeakSobolevJet d 1 (volume.restrict G.domain) G.domain,
        let σ := (((ρ.scaled η).multiplier w τ t).onSubdomain (F.grid_domain N hN).le)
        let ξ := (((ρ.scaled (-η)).multiplier w (-τ) t).onSubdomain (F.grid_domain N hN).le)
        WeakSobolevJet.value e =
          G.reconstruction (G.diagonalTest σ.value f) - (σ.mul σ).map (G.reconstruction f) ∧
        WeakSobolevJet.weightedNorm (w.q t) ξ e ≤ C*h*w.max *
          WeakSobolevJet.weightedNorm (w.q t) σ (G.reconstructionJet f) := by
  obtain ⟨κ,hκ,Hκ⟩ := F.physical_step_comparability hγ
  obtain ⟨ε,hε,C,hC,HC⟩ := TensorGrid.physical_test_residual (openCoordinateBox_isOpen _ _)
    (openCoordinateBox_convex _ _) (openCoordinateBox_isBounded _ _).isCompact_closure ρ hρ hκ
  refine ⟨ε,hε,C,hC,?_⟩
  intro N hN hratio G h
  let j : Fin d := ⟨0,hd⟩
  let k : Fin (N j) := ⟨0,hN j⟩
  have hstep : 0 < step (F.coord j) (N j) k.val := by
    have hn : 0 < (N j:ℝ) := by exact_mod_cast hN j
    exact (div_pos F.lower_pos hn).trans_le (step_lower (F.smooth j) (F.lower_bound j) k.isLt)
  have hh := hstep.trans_le (F.step_le_meshSize N j k)
  exact HC G (F.grid_domain N hN) h hh (fun i b => by
    rw [F.width_nat]; exact Hκ N hN hratio i b) (fun i b => by
    rw [F.width_nat]; exact F.step_le_meshSize N i b)

end ChartFamily
end Papers.arxiv_2610_02983.StretchedCartesian
