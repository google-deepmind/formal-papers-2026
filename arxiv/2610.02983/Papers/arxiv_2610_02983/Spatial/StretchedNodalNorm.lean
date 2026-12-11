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

public import Papers.arxiv_2610_02983.Spatial.StretchedLoadLift
public import Papers.arxiv_2610_02983.Spatial.StretchedNodalMass
public import Papers.arxiv_2610_02983.Spatial.NodalWeightedNorm
public import Papers.arxiv_2610_02983.Spatial.NeighborWeightComparison
import Papers.arxiv_2610_02983.Spatial.WeakProduct

/-! Comparison of the physical diagonal nodal norm with the continuous reconstruction. -/
public noncomputable section

open MeasureTheory Finset Set
namespace Papers.arxiv_2610_02983.StretchedCartesian
variable {d : ℕ}

namespace TensorGrid
variable (G : TensorGrid d)

/-- Nodal L² norm with the physical diagonal dual volumes and a pointwise nodal weight. -/
@[expose] def nodalNorm (w : SpatialCoordinates d → ℝ) (f : CartesianInteriorIndex G.count → ℝ) :
    ℝ := Real.sqrt (∑ i, G.mass (cartesianInteriorLatticeIndex G.count i) *
      (w (G.node (cartesianInteriorLatticeIndex G.count i)) * f i)^2)

private theorem nodalNorm_sq (w : SpatialCoordinates d → ℝ)
    (f : CartesianInteriorIndex G.count → ℝ) :
    (G.nodalNorm w f)^2 = ∑ i, G.mass (cartesianInteriorLatticeIndex G.count i) *
      (w (G.node (cartesianInteriorLatticeIndex G.count i)) * f i)^2 :=
  Real.sq_sqrt (sum_nonneg fun i _ => mul_nonneg (G.mass_pos i).le (sq_nonneg _))

/-- The disjoint-support dual lifting gives a lower norm bound even if the actual
integrated hat masses differ from the physical diagonal dual-cell masses. -/
theorem nodalNorm_le_of_load_bound (σ ξ : BoundedMultiplier (volume.restrict G.domain))
    (hinv : ∀ x, ξ.value x = (σ.value x)⁻¹) (hpos : ∀ x, 0 < σ.value x)
    {C : ℝ} (hC : 0 ≤ C) (hlift : ∀ g, ξ.seminorm (G.loadLift g) ≤ C * G.nodalNorm ξ.value g)
    (f : CartesianInteriorIndex G.count → ℝ) :
    G.nodalNorm σ.value f ≤ C * σ.seminorm (G.reconstruction f) := by
  let a (i : CartesianInteriorIndex G.count) :=
    σ.value (G.node (cartesianInteriorLatticeIndex G.count i))
  let g (i : CartesianInteriorIndex G.count) := (a i)^2 * f i
  let n := G.nodalNorm σ.value f
  have hN : 0 ≤ n := Real.sqrt_nonneg _
  have he : G.nodalNorm ξ.value g = n := by
    apply congrArg Real.sqrt
    apply sum_congr rfl
    intro i _
    rw [hinv]
    change _ * ((a i)⁻¹ * ((a i)^2*f i))^2 = _ * (a i * f i)^2
    rw [show (a i)⁻¹ * ((a i)^2*f i) = a i*f i by field_simp [(hpos _).ne']]
  have hpair : inner ℝ (G.loadLift g) (G.reconstruction f) = n^2 := by
    rw [G.loadLift_pairing, show n^2 = _ from G.nodalNorm_sq σ.value f]
    apply sum_congr rfl
    intro i _
    change _ * ((a i)^2 * f i) * f i = _ * (a i * f i)^2
    ring
  have hc : ∀ᵐ x ∂volume.restrict G.domain, ξ.value x * σ.value x = 1 :=
    Filter.Eventually.of_forall fun x => by rw [hinv, inv_mul_cancel₀ (hpos x).ne']
  have hcs : n^2 ≤ (C*n) * σ.seminorm (G.reconstruction f) := by
    have hab := real_inner_le_norm (ξ.map (G.loadLift g)) (σ.map (G.reconstruction f))
    rw [ξ.inner_map_left, ξ.map_inverse σ hc, hpair] at hab
    have hh := hlift g
    rw [he] at hh
    exact hab.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  by_cases hz : n = 0
  · change n ≤ _
    rw [hz]
    exact mul_nonneg hC (apply_nonneg _ _)
  · have ht : 0 < n := lt_of_le_of_ne hN (Ne.symm hz)
    change n ≤ _
    apply (mul_le_mul_iff_right₀ ht).mp
    simpa only [sq, mul_left_comm, mul_assoc] using hcs

/-- The complete physical vertex quadrature, with the integrated nodal hats as coefficients. -/
theorem assemble_vertex_values (f : CartesianInteriorIndex G.count → ℝ) :
    (∑ b, ∑ p, (volume.real (simplicialCell (G.cell b p).points)/(d+1:ℝ)) *
      ∑ k, G.cellValues f b p k) = ∑ i, G.hatMass i * f i := by
  classical
  let V (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) :=
    volume.real (simplicialCell (G.cell b p).points)/(d+1:ℝ)
  have he (b p k) : V b p * G.cellValues f b p k =
      ∑ i, if b = G.starOrigin i p k then V b p * f i else 0 := by
    simp only [cellValues, nodalValue, mul_sum, mul_ite, mul_zero, G.starOrigin_iff]
  change (∑ b, ∑ p, V b p * ∑ k, _) = _
  simp_rw [mul_sum, he]
  rw [sum_comm]
  have hperm (p : Equiv.Perm (Fin d)) :
      (∑ b, ∑ k, ∑ i, if b = G.starOrigin i p k then V b p * f i else 0) =
        ∑ k, ∑ i, V (G.starOrigin i p k) p * f i := by
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]
    simp
  simp_rw [hperm]
  conv_lhs => enter [2,p]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [← sum_mul]
  rw [G.hatMass_assembly]

/-- On any tensor grid the integrated hat mass is bounded by its physical dual-cell
mass with a constant depending only on dimension. -/
theorem hatMass_le_dualMass (i : CartesianInteriorIndex G.count) :
    G.hatMass i ≤ 2^d * G.mass (cartesianInteriorLatticeIndex G.count i) := by
  let a := cartesianInteriorLatticeIndex G.count i
  let L (j : Fin d) := G.width j (a j-1)
  let R (j : Fin d) := G.width j (a j)
  have hL (j) : 0 ≤ L j := by
    have hj := (i j).isLt
    let k : Fin (G.count j) := ⟨(i j).val, by omega⟩
    have hp := (sub_pos.mpr (G.increasing j k)).le
    simpa [L, a, cartesianInteriorLatticeIndex, k, width] using hp
  have hR (j) : 0 ≤ R j := by
    have hj := (i j).isLt
    let k : Fin (G.count j) := ⟨(i j).val+1, by omega⟩
    have hp := (sub_pos.mpr (G.increasing j k)).le
    simpa [R, a, cartesianInteriorLatticeIndex, k, width] using hp
  have hbound (v : Equiv.Perm (Fin d) × Fin (d+1)) :
      starProduct L R v ≤ 2^d * G.mass a := by
    calc
      _ ≤ ∏ j, (L j+R j) := by
        apply prod_le_prod₀
        · intro j _; split <;> first | exact hL j | exact hR j
        · intro j _; split <;> first
          | exact le_add_of_nonneg_right (hR j)
          | exact le_add_of_nonneg_left (hL j)
      _ = ∏ j, (2*G.meanWidth a j) := prod_congr rfl fun j _ => by
        change L j+R j=2*((L j+R j)/2)
        ring
      _ = _ := by simp [prod_mul_distrib, mass]
  have hh := G.hatMass_eq_starAverage i
  rw [hh]
  have hn : 0 < (Fintype.card (Equiv.Perm (Fin d) × Fin (d+1)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hn).mpr
  exact (sum_le_sum (fun v _ => hbound v)).trans_eq (by simp [a, mul_comm])

private theorem cell_weighted_sq (w : SpatialCoordinates d → ℝ)
    (f : CartesianInteriorIndex G.count → ℝ) (b : ∀ j, Fin (G.count j))
    (p : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    G.cellValues (fun i => (w (G.node (cartesianInteriorLatticeIndex G.count i))*f i)^2) b p k =
      (w ((G.cell b p).points k)*G.cellValues f b p k)^2 := by
  classical
  rw [G.cell_vertex]
  let a := kuhnVertexIndex (G.cellIndex b) p.symm k
  change G.nodalValue _ a = (w (G.node a)*G.nodalValue f a)^2
  by_cases ha : ∃ i, cartesianInteriorLatticeIndex G.count i = a
  · obtain ⟨i,hi⟩ := ha
    rw [← hi, G.nodalValue_at_node, G.nodalValue_at_node]
  · have hn (i) : cartesianInteriorLatticeIndex G.count i ≠ a := fun h => ha ⟨i,h⟩
    simp [nodalValue, hn]

/-- An upper weighted mass estimate for any positive multiplier which is locally
comparable between points of each physical simplex. -/
theorem reconstruction_le_nodalNorm (σ : BoundedMultiplier (volume.restrict G.domain))
    {K : ℝ} (hK : 0 < K) (hσ : ∀ x, 0 < σ.value x)
    (hcell : ∀ l : CartesianCellIndex G.count, ∀ x ∈ G.partition.cell l,
      ∀ y ∈ G.partition.cell l, σ.value x ≤ K*σ.value y)
    (f : CartesianInteriorIndex G.count → ℝ) :
    σ.seminorm (G.reconstruction f) ≤ Real.sqrt (K^4*2^d) * G.nodalNorm σ.value f := by
  let g (i : CartesianInteriorIndex G.count) :=
    (σ.value (G.node (cartesianInteriorLatticeIndex G.count i)) * f i)^2
  let V (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) :=
    volume.real (simplicialCell (G.cell b p).points)/(d+1:ℝ)
  have hlocal (b p) :
      (∫ x in simplicialCell (G.cell b p).points, |σ.value x|^2 *
        (simplexNodalInterpolant (G.cell b p) (G.cellValues f b p) x)^2) ≤
        K^4 * (V b p * ∑ k, G.cellValues g b p k) := by
    let T := G.cell b p
    have hv (k : Fin (d+1)) : T.points k ∈ G.partition.cell (b,p) :=
      subset_convexHull ℝ _ (mem_range_self k)
    have hdom := G.partition.cell_measure_le_domain (openCoordinateBox_isOpen _ _)
      (openCoordinateBox_convex _ _) (b,p)
    have hb : ∀ᵐ x ∂volume.restrict (G.partition.cell (b,p)),
        |σ.value x| ≤ K * σ.value (T.points 0) := by
      filter_upwards [ae_restrict_mem (simplicialCell_measurable T.points)] with x hx
      rw [abs_of_pos (hσ x)]
      exact hcell _ x hx _ (hv 0)
    have hs := weighted_simplex_state_bound T (σ.restrictMeasure hdom) (G.cellValues f b p)
      (fun k => σ.value (T.points k)) hK (hσ _) (fun k =>
        (div_le_iff₀ hK).mpr (by simpa only [mul_comm K] using hcell _ _ (hv 0) _ (hv k))) hb
    apply hs.trans_eq
    simp_rw [show ∀ k, G.cellValues g b p k = _ from G.cell_weighted_sq σ.value f b p]
    dsimp only [T, V]
    field_simp [(show (d:ℝ)+2 ≠ 0 by positivity)]
  have hsum : (σ.seminorm (G.reconstruction f))^2 ≤ K^4 * ∑ i, G.hatMass i * g i := by
    rw [← G.assemble_vertex_values]
    change (σ.seminorm (G.partition.nodalLp _ _ (G.pointValues f)))^2 ≤ _
    rw [G.partition.nodal_weighted_norm_sq_sum (openCoordinateBox_isOpen _ _)
      (openCoordinateBox_convex _ _), Fintype.sum_prod_type, mul_sum]
    apply sum_le_sum
    intro b _
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    change (∫ x in simplicialCell (G.cell b p).points, |σ.value x|^2 *
      (simplexNodalInterpolant (G.cell b p) (fun k =>
        G.pointValues f ((G.cell b p).points k)) x)^2) ≤ _
    simp only [G.pointValues_at_vertex]
    exact hlocal b p
  have hmass : (∑ i, G.hatMass i * g i) ≤ 2^d * ∑ i,
      G.mass (cartesianInteriorLatticeIndex G.count i)*g i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_right (G.hatMass_le_dualMass i) (sq_nonneg _)).trans_eq (by ring)
  apply (sq_le_sq₀ (apply_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  change _ ≤ (K^4*2^d)*(G.nodalNorm σ.value f)^2
  rw [G.nodalNorm_sq, mul_assoc]
  exact hsum.trans (mul_le_mul_of_nonneg_left hmass (by positivity))

end TensorGrid

namespace ChartFamily
variable (F : ChartFamily d)

/-- The maximum oscillation of either allowed weight on a physical simplex. -/
theorem allowed_cell_ratio (G : TensorGrid d)
    (ρ : SpatialProfile (volume.restrict G.domain)) {L h : ℝ} (hL : 0 ≤ L)
    (hρ : ∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain, |ρ.value x - ρ.value y| ≤ L * dist x y)
    (hh : 0 < h) (hmax : ∀ j (k : Fin (G.count j)), G.width j (k.val : ℤ) ≤ h)
    (w : TimeWeight) (τ t η : ℝ) (hη : |η| = 1) (hm : h * w.q t ≤ 1)
    (l : CartesianCellIndex G.count) {x y : SpatialCoordinates d}
    (hx : x ∈ G.partition.cell l) (hy : y ∈ G.partition.cell l) :
    ((ρ.scaled η).multiplier w τ t).value x ≤ Real.exp (L*(d:ℝ)) *
      ((ρ.scaled η).multiplier w τ t).value y := by
  obtain ⟨b,p⟩ := l
  have hd := cartesianKuhnSimplex_dist_le (fun j => G.coord j (G.cellIndex b j))
    (fun j => G.width j (G.cellIndex b j)) (G.width_cell_pos b) 0 p.symm h hh
    (fun j => hmax j (b j)) hx hy
  have hb := (hρ x (G.cell_inside (b,p) hx) y (G.cell_inside (b,p) hy)).trans
    (mul_le_mul_of_nonneg_left hd hL)
  have he : Real.exp ((L*((d:ℝ)*h))*w.q t) ≤ Real.exp (L*(d:ℝ)) := by
    apply Real.exp_le_exp.mpr
    calc
      _ = (L*(d:ℝ))*(h*w.q t) := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hm (mul_nonneg hL (Nat.cast_nonneg d))
  exact (ρ.scaled_multiplier_spatial_le η hη w τ t hb).trans
    (mul_le_mul_of_nonneg_right he (ρ.scaled_multiplier_pos η w τ t y).le)

/-- The two weighted reconstruction inequalities for the physical diagonal nodal mass,
uniformly in the finite tensor mesh and all allowed reciprocal weight pairs. -/
theorem physical_mass_comparison {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ (1:ℝ), ∀ (N : Fin d → ℕ) (h : ℝ), 0 < h →
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      let G := F.grid N
      ∀ (ρ : SpatialProfile (volume.restrict G.domain)),
      (∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain, |ρ.value x-ρ.value y| ≤ L*dist x y) →
      ∀ (w : TimeWeight) (τ t η : ℝ), |η| = 1 → h*w.q t ≤ 1 →
      let σ := (ρ.scaled η).multiplier w τ t
      ∀ f : CartesianInteriorIndex N → ℝ,
        G.nodalNorm σ.value f ≤ C * σ.seminorm (G.reconstruction f) ∧
        σ.seminorm (G.reconstruction f) ≤ C * G.nodalNorm σ.value f := by
  obtain ⟨D,hD,HD⟩ := F.physical_load_right_inverse hL
  let K := Real.exp (L*(d:ℝ))
  let U := Real.sqrt (K^4*2^d)
  let C := max 1 (max D U)
  have hDC : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hUC : U ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro N h hh hmesh G ρ hρ w τ t η hη hm σ f
  let ξ := (ρ.scaled (-η)).multiplier w (-τ) t
  have hmax (j) (k : Fin (G.count j)) : G.width j (k.val : ℤ) ≤ h := by
    rw [F.width_nat]
    exact hmesh j k
  constructor
  · apply (G.nodalNorm_le_of_load_bound σ ξ (ρ.scaled_multiplier_inverse_value η w τ t)
      (ρ.scaled_multiplier_pos η w τ t) hD (fun g =>
        (HD N h hh hmesh ρ hρ w (-τ) t (-η) (by rwa [abs_neg]) hm g).2) f).trans
    exact mul_le_mul_of_nonneg_right hDC (apply_nonneg _ _)
  · apply (G.reconstruction_le_nodalNorm σ (Real.exp_pos _)
      (ρ.scaled_multiplier_pos η w τ t) (fun l _ hx _ hy =>
        allowed_cell_ratio G ρ hL hρ hh hmax w τ t η hη hm l hx hy) f).trans
    exact mul_le_mul_of_nonneg_right hUC (Real.sqrt_nonneg _)

/-- The unweighted nodal mass is equivalent to the usual L² norm of the H¹₀ reconstruction
on every mesh satisfying the numerical threshold for the constant unit time weight. -/
theorem physical_unweighted_mass_comparison :
    ∃ C ≥ (1:ℝ), ∀ (N : Fin d → ℕ) (h : ℝ), 0 < h → h ≤ 1 →
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      ∀ f : CartesianInteriorIndex N → ℝ, let G := F.grid N
        G.nodalNorm (fun _ => 1) f ≤ C * ‖G.reconstruction f‖ ∧
          ‖G.reconstruction f‖ ≤ C * G.nodalNorm (fun _ => 1) f := by
  obtain ⟨C,hC,HC⟩ := F.physical_mass_comparison (L := 0) le_rfl
  refine ⟨C,hC,?_⟩
  intro N h hh hone hmesh f G
  let ρ : SpatialProfile (volume.restrict G.domain) := ⟨0, aestronglyMeasurable_const, 0,
    le_rfl, Filter.Eventually.of_forall fun _ => by simp⟩
  let w : TimeWeight := ⟨fun _ => 1, 1, fun _ => le_rfl, fun _ => le_rfl⟩
  let σ := (ρ.scaled 1).multiplier w 0 0
  have hσ : σ.value = fun _ => 1 := by
    funext x
    change (1:ℝ)^(0:ℝ) * Real.exp ((1*0)*1) = 1
    simp
  have hmap (u : Lp ℝ 2 (volume.restrict G.domain)) : σ.map u = u := by
    apply Lp.ext
    filter_upwards [σ.map_ae u] with x hx
    rw [hx,hσ,one_smul]
  have H := HC N h hh hmesh ρ (by intro x _ y _; simp [ρ]) w 0 0 1 (by norm_num)
    (by simpa [w] using hone) f
  change G.nodalNorm σ.value f ≤ C*σ.seminorm (G.reconstruction f) ∧
    σ.seminorm (G.reconstruction f) ≤ C*G.nodalNorm σ.value f at H
  simpa only [hσ, σ.seminorm_apply, hmap] using H

end ChartFamily

end Papers.arxiv_2610_02983.StretchedCartesian
