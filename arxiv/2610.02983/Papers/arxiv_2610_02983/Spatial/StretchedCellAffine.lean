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

public import Papers.arxiv_2610_02983.Spatial.StretchedAffineMoment
public import Papers.arxiv_2610_02983.Spatial.StretchedLocalStability
public import Papers.arxiv_2610_02983.Spatial.DerivativeFiberNorm

/-! Local value and gradient norms of the actual affine-moment defect on physical cells. -/
public noncomputable section

open MeasureTheory Finset Set
namespace Papers.arxiv_2610_02983.StretchedCartesian
variable {d : ℕ}
namespace TensorGrid
variable (G : TensorGrid d)

/-- Each vertex inside the physical box is indexed by the actual interior lattice type. -/
theorem interior_index_of_vertex (l : CartesianCellIndex G.count) (k : Fin (d + 1))
    (hk : (G.cell l.1 l.2).points k ∈ G.domain) :
    ∃ i, cartesianInteriorLatticeIndex G.count i =
      kuhnVertexIndex (G.cellIndex l.1) l.2.symm k := by
  let z := kuhnVertexIndex (G.cellIndex l.1) l.2.symm k
  rw [G.cell_vertex] at hk
  have hz (j : Fin d) : 0 < z j ∧ z j < G.count j := by
    have hj := hk j
    change G.coord j 0 < G.coord j (z j) ∧ G.coord j (z j) < G.coord j (G.count j) at hj
    have hl := (l.1 j).isLt
    have bounds : 0 ≤ z j ∧ z j ≤ G.count j := by
      dsimp only [z, kuhnVertexIndex, cellIndex]
      split_ifs <;> omega
    exact ⟨lt_of_le_of_ne bounds.1 (fun he => hj.1.ne (congrArg (G.coord j) he)),
      lt_of_le_of_ne bounds.2 (fun he => hj.2.ne (congrArg (G.coord j) he))⟩
  let a : CartesianInteriorIndex G.count := fun j => ⟨(z j-1).toNat, by have := hz j; omega⟩
  refine ⟨a,?_⟩
  funext j
  have := hz j
  change ((z j-1).toNat:ℤ)+1 = z j
  omega

private theorem affine_cell_value (T : Affine.Simplex ℝ (SpatialCoordinates d) d)
    (p : SpatialCoordinates d →ᵃ[ℝ] ℝ) :
    ‖simplexNodalLp T (fun k => p (T.points k))‖ =
      bochnerL2Norm (volume.restrict (simplicialCell T.points)) p := by
  apply ((bochnerL2Norm_congr_ae ?_).trans (bochnerL2Norm_coe _)).symm
  rw [← simplexNodalInterpolant_reproduces T p]
  simpa only [simplexNodalInterpolant_reproduces] using
    (simplexNodalLp_ae T (fun k => p (T.points k))).symm

/-- A perturbation of all vertex values by a relative affine error gives an L²
bound involving the actual local polynomial norm and gradient norm. -/
theorem affine_cell_perturbation :
    ∃ D > (0:ℝ), ∀ (T : Affine.Simplex ℝ (SpatialCoordinates d) d)
      (p : SpatialCoordinates d →ᵃ[ℝ] ℝ) (e : Fin (d+1) → ℝ) (a : ℝ), 0 ≤ a →
      (∀ k, |e k| ≤ a*(|p (T.points k)| + ‖p.linear.toContinuousLinearMap‖)) →
      let μ := volume.restrict (simplicialCell T.points)
      ‖simplexNodalLp T e‖ ≤ D*a*(bochnerL2Norm μ p +
        bochnerL2Norm μ (fun _ => derivativeOneFiber (affineScalarDerivative p))) := by
  obtain ⟨B,hB,HB⟩ := derivativeOneFiber_reverse_bound (d := d)
  let n := (d+1:ℝ)
  let D := Real.sqrt (2*(d+2:ℝ)+2*B^2)
  have hn : 0 < n := by dsimp only [n]; positivity
  refine ⟨D,Real.sqrt_pos.mpr (by positivity),?_⟩
  intro T p e a ha he μ
  let v (k : Fin (d+1)) := p (T.points k)
  let V := volume.real (simplicialCell T.points)
  let A := affineScalarDerivative p
  let P := bochnerL2Norm μ p
  let S := bochnerL2Norm μ (fun _ => derivativeOneFiber A)
  have hV : 0 ≤ V := measureReal_nonneg
  have hP : 0 ≤ P := bochnerL2Norm_nonneg _
  have hS : 0 ≤ S := bochnerL2Norm_nonneg _
  have hconst : S^2 = V*‖derivativeOneFiber A‖^2 := by
    rw [show S = bochnerL2Norm μ (fun _ => derivativeOneFiber A) from rfl]
    rw [bochnerL2Norm_sq_integral (memLp_const _)]
    simp [μ, V]
  have hP' : V/n*∑ k, (v k)^2 ≤ (d+2:ℝ)*P^2 := by
    have hv := (integral_simplexNodalInterpolant_sq_bounds T v).1
    have heq : P^2 = ∫ x in simplicialCell T.points, (simplexNodalInterpolant T v x)^2 := by
      rw [show P = ‖simplexNodalLp T v‖ from (affine_cell_value T p).symm, simplexNodalLp_norm_sq]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [← heq] at hv
    apply (div_le_iff₀' (by positivity : 0 < (d+2:ℝ))).mp
    exact (show V/n*(∑ k, (v k)^2)/(d+2) =
      volume.real (simplicialCell T.points)/((d+1:ℝ)*(d+2))*∑ k, (v k)^2 by
        dsimp only [n,V]; field_simp).trans_le hv
  have hs' : V*‖A‖^2 ≤ B^2*S^2 := by
    rw [hconst]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (HB A) 2
    exact (mul_le_mul_of_nonneg_left hsq hV).trans_eq (by ring)
  have ht (k) : (e k)^2 ≤ (2*a^2)*((v k)^2+‖A‖^2) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (he k) 2
    rw [sq_abs, mul_pow] at h
    apply h.trans
    have hy : (|v k|+‖A‖)^2 ≤ 2*((v k)^2+‖A‖^2) := by
      nlinarith only [sq_nonneg (|v k|-‖A‖), sq_abs (v k)]
    exact (mul_le_mul_of_nonneg_left hy (sq_nonneg _)).trans_eq (by ring)
  have hsum : V/n*∑ k, (e k)^2 ≤ (2*a^2)*((d+2:ℝ)*P^2+B^2*S^2) := by
    apply (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ht k) (div_nonneg hV hn.le)).trans
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one]
    apply le_trans (b := (2*a^2)*(V/n*(∑ k, (v k)^2)+V*‖A‖^2))
    · apply le_of_eq
      dsimp only [n]
      field_simp
    · exact mul_le_mul_of_nonneg_left (add_le_add hP' hs') (by positivity)
  have hbound : (d+2:ℝ)*P^2+B^2*S^2 ≤ ((d+2:ℝ)+B^2)*(P+S)^2 := by
    apply (add_le_add
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hP (le_add_of_nonneg_right hS) 2) (by positivity))
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hS (le_add_of_nonneg_left hP) 2) (sq_nonneg _))).trans_eq
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ha)
    (add_nonneg hP hS))).mp
  apply (simplex_value_norm_sq_le T e).trans (hsum.trans _)
  apply (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2*a^2)).trans_eq
  rw [mul_pow,mul_pow, Real.sq_sqrt (by positivity)]
  ring

end TensorGrid
namespace ChartFamily
variable (F : ChartFamily d)

/-- The local defect of the genuine normalized moment on an affine polynomial vanishing
at the boundary vertices of the current cell. Its constant is uniform over meshes and cells. -/
theorem physical_affine_cell_error :
    ∃ C > (0:ℝ), ∀ (N : Fin d → ℕ) (h : ℝ), 0 ≤ h →
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      let G := F.grid N
      ∀ (l : CartesianCellIndex N) (p : SpatialCoordinates d →ᵃ[ℝ] ℝ),
      let T := G.cell l.1 l.2
      (∀ k, T.points k ∉ G.domain → p (T.points k) = 0) →
      let μ := volume.restrict (simplicialCell T.points)
      let u := boundedAffineLp (S := G.domain) (openCoordinateBox_isBounded _ _) p
      let e := fun k => G.cellValues (G.moment u) l.1 l.2 k - p (T.points k)
      ‖simplexNodalLp T e‖ ≤ C*h^2*(bochnerL2Norm μ p +
        bochnerL2Norm μ (fun _ => derivativeOneFiber (affineScalarDerivative p))) := by
  obtain ⟨A,hA,HA⟩ := F.physical_affine_moment_estimate
  obtain ⟨D,hD,HD⟩ := TensorGrid.affine_cell_perturbation (d := d)
  refine ⟨D*(A+1),by positivity,?_⟩
  intro N h hh hmesh G l p T hp μ u e
  have ht (k : Fin (d+1)) :
      |e k| ≤ (A*h^2)*(|p (T.points k)|+‖p.linear.toContinuousLinearMap‖) := by
    by_cases hk : T.points k ∈ G.domain
    · obtain ⟨i,hi⟩ := G.interior_index_of_vertex l k hk
      have hpt : T.points k = G.node (cartesianInteriorLatticeIndex N i) :=
        (G.cell_vertex l.1 l.2 k).trans (congrArg G.node hi.symm)
      have he : e k = G.moment u i - p (T.points k) := by
        change G.nodalValue (G.moment u) _ - _ = _
        rw [← hi, G.nodalValue_at_node]
      rw [he,hpt]
      exact HA N h hh hmesh i p
    · have hf : T.points k ∈ frontier G.domain := by
        exact ⟨G.cell_inside l (subset_convexHull ℝ _ (Set.mem_range_self k)),
          fun hin => hk (interior_subset hin)⟩
      have he : e k = 0 := by
        change G.cellValues (G.moment u) l.1 l.2 k - p (T.points k) = 0
        exact sub_eq_zero.mpr ((G.pointValues_at_vertex (G.moment u) l.1 l.2 k).symm.trans
          ((G.pointValues_zero_boundary _ hf).trans (hp k hk).symm))
      rw [he,abs_zero]
      positivity
  apply (HD T p e (A*h^2) (mul_nonneg hA (sq_nonneg _)) ht).trans
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (bochnerL2Norm_nonneg _) (bochnerL2Norm_nonneg _))
  rw [mul_add, mul_one, add_mul]
  nlinarith only [mul_nonneg hD.le (sq_nonneg h)]

end ChartFamily
end Papers.arxiv_2610_02983.StretchedCartesian
