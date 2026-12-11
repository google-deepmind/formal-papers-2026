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

public import Papers.arxiv_2610_02983.Spatial.StretchedKuhnReconstruction
public import Papers.arxiv_2610_02983.Spatial.SimplexLoadPolynomial
public import Papers.arxiv_2610_02983.Spatial.StretchedPhysicalWeight

/-! An exact right inverse of the physical mass-normalized moment map. Each
interior node uses the dual barycentric polynomial on one incident simplex. -/
public noncomputable section

open MeasureTheory Finset Set
namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
variable {d : ℕ} (G : TensorGrid d)

/-- One distinct physical simplex issuing from each interior node. -/
@[expose] def loadCell (i : CartesianInteriorIndex G.count) : CartesianCellIndex G.count :=
  (cartesianInteriorToBox G.count i, Equiv.refl _)

theorem loadCell_injective : Function.Injective G.loadCell := fun _ _ h =>
  cartesianInteriorToBox_injective G.count (congrArg Prod.fst h)

/-- The physical Kuhn simplex in the cell based at the interior node, with axes taken in their
original order. -/
abbrev loadSimplex (i : CartesianInteriorIndex G.count) := G.cell (G.loadCell i).1 (G.loadCell i).2

private theorem cellValues_base (f : CartesianInteriorIndex G.count → ℝ)
    (i : CartesianInteriorIndex G.count) :
    G.cellValues f (G.loadCell i).1 (G.loadCell i).2 0 = f i := by
  have he : kuhnVertexIndex (G.cellIndex (G.loadCell i).1) (G.loadCell i).2.symm 0 =
      cartesianInteriorLatticeIndex G.count i := by
    funext j
    simp [kuhnVertexIndex, cellIndex, loadCell, cartesianInteriorToBox,
      cartesianInteriorLatticeIndex]
  rw [cellValues, he, G.nodalValue_at_node]

private theorem loadCellVolume_pos (i : CartesianInteriorIndex G.count) :
    0 < volume.real (simplicialCell (G.loadSimplex i).points) := by
  rw [loadSimplex, cell, cartesianKuhnSimplex_volume]
  exact div_pos (prod_pos fun j _ => G.width_cell_pos _ j)
    (by exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin d)))

/-- The nodal mass times the number of simplex vertices, divided by the volume of the selected
physical simplex. -/
@[expose] def loadScale (i : CartesianInteriorIndex G.count) : ℝ :=
  G.mass (cartesianInteriorLatticeIndex G.count i) * (d+1:ℝ) /
    volume.real (simplicialCell (G.loadSimplex i).points)

/-- The affine polynomial (d + 2)λ₀ − 1 on physical space, where λ₀ is the barycentric
coordinate of the base vertex of the selected simplex. -/
@[expose] def loadDual (i : CartesianInteriorIndex G.count) (x : SpatialCoordinates d) : ℝ :=
  (d+2:ℝ)*simplexBarycentric (G.loadSimplex i) 0 x-1

private theorem loadDual_continuous (i : CartesianInteriorIndex G.count) :
    Continuous (G.loadDual i) :=
  (continuous_const.mul (simplexBarycentric _ _).continuous_of_finiteDimensional).sub
    continuous_const

/-- The scaled dual barycentric polynomial on the selected simplex, extended by zero outside
that simplex. -/
@[expose] def loadBasisFunction (i : CartesianInteriorIndex G.count) : SpatialCoordinates d → ℝ :=
  (simplicialCell (G.loadSimplex i).points).indicator (fun x => G.loadScale i * G.loadDual i x)

theorem loadBasis_memLp (i : CartesianInteriorIndex G.count) :
    MemLp (G.loadBasisFunction i) 2 (volume.restrict G.domain) := by
  apply MemLp.restrict
  rw [loadBasisFunction,
    memLp_indicator_iff_restrict (simplicialCell_measurable _).nullMeasurableSet]
  have hs : Continuous (fun x => G.loadScale i * G.loadDual i x) :=
    continuous_const.mul (G.loadDual_continuous i)
  obtain ⟨B,hB⟩ := (simplicialCell_compact (G.loadSimplex i).points).exists_bound_of_continuousOn
    hs.continuousOn
  apply MemLp.of_bound hs.aestronglyMeasurable B
  filter_upwards [ae_restrict_mem (simplicialCell_measurable (G.loadSimplex i).points)]
        with x hx
  exact hB x hx

/-- The square-integrable load basis element represented by the scaled dual barycentric
polynomial supported on the selected simplex. -/
@[expose] def loadBasis (i : CartesianInteriorIndex G.count) : Lp ℝ 2 (volume.restrict G.domain) :=
  (G.loadBasis_memLp i).toLp _

/-- An L² load lifting with uniformly local support at the interior nodes. -/
@[expose] def loadLift (f : CartesianInteriorIndex G.count → ℝ) :
    Lp ℝ 2 (volume.restrict G.domain) :=
  ∑ i, f i • G.loadBasis i

private theorem local_moment (i : CartesianInteriorIndex G.count) (c : Fin (d + 1) → ℝ) :
    (∫ x in simplicialCell (G.loadSimplex i).points,
      G.loadDual i x * simplexNodalInterpolant (G.loadSimplex i) c x) =
      c 0 * (volume.real (simplicialCell (G.loadSimplex i).points)/(d+1:ℝ)) := by
  simp only [simplexNodalInterpolant_apply, mul_sum]
  have he (x : SpatialCoordinates d) (k : Fin (d+1)) :
      G.loadDual i x * (c k * simplexBarycentric (G.loadSimplex i) k x) =
        c k * (G.loadDual i x * simplexBarycentric (G.loadSimplex i) k x) := by ring
  simp_rw [he]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, loadDual, integral_simplex_dual_barycentric,
      mul_ite, mul_zero, sum_ite_eq, Finset.mem_univ, ite_true]
  · intro k _
    exact (continuous_const.mul ((G.loadDual_continuous i).mul
      (simplexBarycentric _ _).continuous_of_finiteDimensional)).continuousOn.integrableOn_compact
        (simplicialCell_compact _)

theorem loadBasis_pairing (i : CartesianInteriorIndex G.count)
    (g : CartesianInteriorIndex G.count → ℝ) :
    inner ℝ (G.loadBasis i) (G.reconstruction g) =
      G.mass (cartesianInteriorLatticeIndex G.count i) * g i := by
  let U := simplicialCell (G.loadSimplex i).points
  let P := G.partition.nodalFunction (G.pointValues g)
  have hb : G.loadBasis i =ᵐ[volume.restrict G.domain] G.loadBasisFunction i :=
    (G.loadBasis_memLp i).coeFn_toLp
  have hg : G.reconstruction g =ᵐ[volume.restrict G.domain] P :=
    G.partition.nodalLp_ae (openCoordinateBox_isOpen _ _).measurableSet
      G.partition_faceMatching (G.pointValues g)
  rw [L2.inner_def]
  calc
    _ = ∫ x in G.domain, U.indicator (fun y => G.loadScale i * (G.loadDual i y * P y)) x := by
      apply integral_congr_ae
      filter_upwards [hb,hg] with x hx hy
      rw [hx, hy, loadBasisFunction]
      change inner ℝ (U.indicator _ x) (P x) = U.indicator _ x
      by_cases h : x ∈ U
      · simp only [indicator_of_mem h, RCLike.inner_apply, conj_trivial]
        ring
      · simp only [indicator_of_notMem h, inner_zero_left]
    _ = ∫ x in U, G.loadScale i * (G.loadDual i x * P x) := by
      have hm : (volume.restrict G.domain).restrict U = volume.restrict U :=
        G.partition.cell_restrict_domain (openCoordinateBox_isOpen _ _)
          (openCoordinateBox_convex _ _) (G.loadCell i)
      rw [integral_indicator (simplicialCell_measurable _)]
      exact congrArg (fun μ => ∫ x, G.loadScale i * (G.loadDual i x * P x) ∂μ) hm
    _ = G.loadScale i * ∫ x in U, G.loadDual i x *
        simplexNodalInterpolant (G.loadSimplex i)
          (G.cellValues g (G.loadCell i).1 (G.loadCell i).2) x := by
      rw [integral_const_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (simplicialCell_measurable (G.loadSimplex i).points)]
        with x hx
      have he := G.partition.nodalFunction_on_cell G.partition_faceMatching (G.pointValues g)
        (G.loadCell i) hx
      change P x = simplexNodalInterpolant (G.loadSimplex i)
        (fun k => G.pointValues g ((G.loadSimplex i).points k)) x at he
      rw [he]
      simp only [loadSimplex, G.pointValues_at_vertex]
    _ = _ := by
      rw [G.local_moment, G.cellValues_base, loadScale]
      field_simp [(G.loadCellVolume_pos i).ne', (show (d+1:ℝ) ≠ 0 by positivity)]

/-- Physical mass-duality identity for every pair of independent nodal arrays. -/
theorem loadLift_pairing (f g : CartesianInteriorIndex G.count → ℝ) :
    inner ℝ (G.loadLift f) (G.reconstruction g) =
      ∑ i, G.mass (cartesianInteriorLatticeIndex G.count i) * f i * g i := by
  change inner ℝ (∑ i, f i • G.loadBasis i) (G.reconstruction g) = _
  rw [sum_inner]
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_left, G.loadBasis_pairing]
  ring

/-- The moment map given by L² pairing against the actual reconstructed nodal hat and
normalization by the physical dual cell volume. -/
@[expose] def moment (u : Lp ℝ 2 (volume.restrict G.domain))
    (i : CartesianInteriorIndex G.count) : ℝ :=
  (G.mass (cartesianInteriorLatticeIndex G.count i))⁻¹ *
  inner ℝ u (G.reconstruction (fun j => if i = j then 1 else 0))

theorem moment_loadLift (f : CartesianInteriorIndex G.count → ℝ) :
    G.moment (G.loadLift f) = f := by
  funext i
  rw [moment, G.loadLift_pairing]
  simp [mul_ite, (G.mass_pos i).ne']

theorem loadBasis_orthogonal (σ : BoundedMultiplier (volume.restrict G.domain))
    {i j : CartesianInteriorIndex G.count} (hij : i ≠ j) :
    inner ℝ (σ.map (G.loadBasis i)) (σ.map (G.loadBasis j)) = 0 := by
  have he (k : CartesianInteriorIndex G.count) : G.loadBasis k =ᵐ[volume.restrict G.domain]
      G.loadBasisFunction k := (G.loadBasis_memLp k).coeFn_toLp
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [σ.map_ae (G.loadBasis i), σ.map_ae (G.loadBasis j), he i, he j,
    G.partition.ae_partition (openCoordinateBox_isOpen _ _).measurableSet]
    with x hwi hwj hi hj hcell
  obtain ⟨l, _, hunique⟩ := hcell
  by_cases h : x ∈ simplicialCell (G.loadSimplex i).points
  · have hn : x ∉ simplicialCell (G.loadSimplex j).points := fun h' =>
      hij (G.loadCell_injective ((hunique (G.loadCell i) h).trans (hunique (G.loadCell j) h').symm))
    rw [hwj, hj, loadBasisFunction, indicator_of_notMem hn, smul_zero, inner_zero_right]
    rfl
  · rw [hwi, hi, loadBasisFunction, indicator_of_notMem h, smul_zero, inner_zero_left]
    rfl

theorem loadLift_weighted_sq (σ : BoundedMultiplier (volume.restrict G.domain))
    (f : CartesianInteriorIndex G.count → ℝ) :
    (σ.seminorm (G.loadLift f))^2 =
      ∑ i, (f i)^2 * (σ.seminorm (G.loadBasis i))^2 := by
  classical
  let v (i : CartesianInteriorIndex G.count) := f i • σ.map (G.loadBasis i)
  have he : σ.map (G.loadLift f) = ∑ i, v i := by
    change σ.linearMap (∑ i, f i • G.loadBasis i) = _
    rw [map_sum]
    exact sum_congr rfl fun _ _ => map_smul _ _ _
  rw [σ.seminorm_apply, ← real_inner_self_eq_norm_sq, he, sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum, sum_eq_single i]
  · change inner ℝ (f i • σ.map (G.loadBasis i)) (f i • σ.map (G.loadBasis i)) = _
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, σ.seminorm_apply]
    ring
  · intro j _ hji
    simp [v, real_inner_smul_left, real_inner_smul_right, G.loadBasis_orthogonal σ hji.symm]
  · simp

private theorem loadMass_le_volume {Q : ℝ}
    (H : ∀ (b : ∀ j, Fin (G.count j)) (j : Fin d), 0 < (b j).val →
      G.meanWidth (G.cellIndex b) j ≤ Q * G.width j (G.cellIndex b j))
    (i : CartesianInteriorIndex G.count) :
    G.mass (cartesianInteriorLatticeIndex G.count i) ≤
      (Q^d*Fintype.card (Equiv.Perm (Fin d))) *
        volume.real (simplicialCell (G.loadSimplex i).points) := by
  let b := (G.loadCell i).1
  have hid : G.cellIndex b = cartesianInteriorLatticeIndex G.count i := by
    funext j
    simp [cellIndex, b, loadCell, cartesianInteriorToBox, cartesianInteriorLatticeIndex]
  have hb (j) : 0 < (b j).val := Nat.zero_lt_succ _
  have hp : (∏ j, G.meanWidth (cartesianInteriorLatticeIndex G.count i) j) ≤
      ∏ j, Q * G.width j (G.cellIndex b j) := by
    apply Finset.prod_le_prod₀ (fun j _ => (G.meanWidth_pos i j).le)
    intro j _
    simpa only [hid] using H b j (hb j)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at hp
  apply hp.trans_eq
  rw [loadSimplex, cell, cartesianKuhnSimplex_volume]
  change _ = _ * ((∏ j, G.width j (G.cellIndex b j)) / _)
  have hn : (Fintype.card (Equiv.Perm (Fin d)) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin d))).ne'
  field_simp [hn]

private theorem loadDual_bound (i : CartesianInteriorIndex G.count) {x : SpatialCoordinates d}
    (hx : x ∈ simplicialCell (G.loadSimplex i).points) : |G.loadDual i x| ≤ d+1 := by
  have hlo := simplexBarycentric_nonneg (G.loadSimplex i) hx 0
  have hu := simplexBarycentric_le_one (G.loadSimplex i) 0 hx
  have hd : 0 ≤ (d:ℝ)+2 := by positivity
  apply abs_le.mpr
  dsimp only [loadDual]
  constructor <;> nlinarith only [mul_nonneg hd hlo, mul_le_mul_of_nonneg_left hu hd,
    (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

private theorem basis_weighted_sq_le (σ : BoundedMultiplier (volume.restrict G.domain))
    (i : CartesianInteriorIndex G.count) {K M : ℝ} (hK : 0 ≤ K)
    (a : ℝ) (hσ : ∀ x ∈ simplicialCell (G.loadSimplex i).points, |σ.value x| ≤ K * |a|)
    (hmass : G.mass (cartesianInteriorLatticeIndex G.count i) ≤
      M * volume.real (simplicialCell (G.loadSimplex i).points)) :
    (σ.seminorm (G.loadBasis i))^2 ≤ (K^2*(d+1:ℝ)^4*M) *
      (G.mass (cartesianInteriorLatticeIndex G.count i) * a^2) := by
  let U := simplicialCell (G.loadSimplex i).points
  let V := volume.real U
  let m := G.mass (cartesianInteriorLatticeIndex G.count i)
  let c := G.loadScale i
  have hm : 0 ≤ m := (G.mass_pos i).le
  have hV : 0 < V := G.loadCellVolume_pos i
  have hc : 0 ≤ c := div_nonneg (mul_nonneg hm (by positivity)) hV.le
  let B := (K*|a| * (c*(d+1:ℝ)))^2
  have hb : G.loadBasis i =ᵐ[volume.restrict G.domain] G.loadBasisFunction i :=
    (G.loadBasis_memLp i).coeFn_toLp
  have hpoint : ∀ᵐ x ∂volume.restrict G.domain,
      |σ.value x|^2 * ‖G.loadBasis i x‖^2 ≤ U.indicator (fun _ => B) x := by
    filter_upwards [hb] with x hx
    rw [hx, loadBasisFunction]
    change |σ.value x|^2 * ‖U.indicator _ x‖^2 ≤ _
    by_cases h : x ∈ U
    · rw [indicator_of_mem h, indicator_of_mem h, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
      rw [← mul_pow]
      exact (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (mul_nonneg hc (abs_nonneg _)))
        (mul_nonneg (mul_nonneg hK (abs_nonneg _)) (mul_nonneg hc (by positivity)))).mpr
        (mul_le_mul (hσ x h) (mul_le_mul_of_nonneg_left (G.loadDual_bound i h) hc)
          (mul_nonneg hc (abs_nonneg _)) (mul_nonneg hK (abs_nonneg _)))
    · simp [indicator_of_notMem h]
  have hU : MeasurableSet U := simplicialCell_measurable _
  have hr : (volume.restrict G.domain).restrict U = volume.restrict U :=
    G.partition.cell_restrict_domain (openCoordinateBox_isOpen _ _) (openCoordinateBox_convex _ _)
      (G.loadCell i)
  have hnorm : (σ.seminorm (G.loadBasis i))^2 ≤ V*B := by
    rw [σ.seminorm_sq_integral]
    apply (integral_mono_ae (σ.integrable_density _)
      ((integrable_const B).indicator hU) hpoint).trans_eq
    rw [integral_indicator hU, hr, integral_const, measureReal_restrict_apply_univ]
    rfl
  apply hnorm.trans
  have hmv : m^2 / V ≤ M*m := by
    apply (div_le_iff₀ hV).2
    nlinarith only [mul_le_mul_of_nonneg_right hmass hm]
  calc
    _ = (K^2*(d+1:ℝ)^4*a^2)*(m^2/V) := by
      dsimp only [B, c, loadScale]
      change V * (K * |a| * (m*(d+1:ℝ)/V*(d+1:ℝ)))^2 = _
      rw [mul_pow, mul_pow K, sq_abs]
      field_simp [hV.ne']
    _ ≤ (K^2*(d+1:ℝ)^4*a^2)*(M*m) :=
      mul_le_mul_of_nonneg_left hmv (by positivity)
    _ = _ := by
      change _ = _ * (m * a^2)
      ring

/-- The weighted stability estimate uses only one disjoint physical simplex per node. -/
theorem loadLift_weighted_bound (σ : BoundedMultiplier (volume.restrict G.domain))
    (a f : CartesianInteriorIndex G.count → ℝ) {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hσ : ∀ i, ∀ x ∈ simplicialCell (G.loadSimplex i).points, |σ.value x| ≤ K * |a i|)
    (hm : ∀ i, G.mass (cartesianInteriorLatticeIndex G.count i) ≤
      M * volume.real (simplicialCell (G.loadSimplex i).points)) :
    σ.seminorm (G.loadLift f) ≤ Real.sqrt (K^2 * (d+1:ℝ)^4 * M) *
      Real.sqrt (∑ i, G.mass (cartesianInteriorLatticeIndex G.count i) * (a i * f i)^2) := by
  let A := K^2 * (d+1:ℝ)^4 * M
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsum : 0 ≤ ∑ i, G.mass (cartesianInteriorLatticeIndex G.count i) * (a i * f i)^2 :=
    sum_nonneg fun i _ => mul_nonneg (G.mass_pos i).le (sq_nonneg _)
  apply (sq_le_sq₀ (by rw [σ.seminorm_apply]; positivity)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hsum, G.loadLift_weighted_sq, mul_sum]
  apply sum_le_sum
  intro i _
  apply (mul_le_mul_of_nonneg_left (G.basis_weighted_sq_le σ i hK (a i) (hσ i) (hm i))
    (sq_nonneg (f i))).trans_eq
  ring

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid

namespace Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily
variable {d : ℕ} (F : ChartFamily d)

private theorem weight_on_loadSimplex (G : TensorGrid d)
    (ρ : SpatialProfile (volume.restrict G.domain)) {L h : ℝ} (hL : 0 ≤ L)
    (hρ : ∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain, |ρ.value x - ρ.value y| ≤ L * dist x y)
    (hh : 0 < h) (hmax : ∀ j (k : Fin (G.count j)), G.width j (k.val : ℤ) ≤ h)
    (w : TimeWeight) (τ t η : ℝ) (hη : |η| = 1) (hm : h * w.q t ≤ 1)
    (i : CartesianInteriorIndex G.count) {x : SpatialCoordinates d}
    (hx : x ∈ simplicialCell (G.loadSimplex i).points) :
    |((ρ.scaled η).multiplier w τ t).value x| ≤ Real.exp (L*(d:ℝ)) *
      |((ρ.scaled η).multiplier w τ t).value
        (G.node (cartesianInteriorLatticeIndex G.count i))| := by
  let b := (G.loadCell i).1
  let p := (G.loadCell i).2
  let y := G.node (cartesianInteriorLatticeIndex G.count i)
  have hv : (G.cell b p).points 0 = y := by
    rw [G.cell_vertex]
    apply congrArg G.node
    funext j
    simp [kuhnVertexIndex, TensorGrid.cellIndex, b, TensorGrid.loadCell,
      cartesianInteriorToBox, cartesianInteriorLatticeIndex]
  have hy : y ∈ simplicialCell (G.cell b p).points := hv ▸
    subset_convexHull ℝ _ (mem_range_self 0)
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
  rw [abs_of_pos (ρ.scaled_multiplier_pos η w τ t _),
    abs_of_pos (ρ.scaled_multiplier_pos η w τ t _)]
  exact (ρ.scaled_multiplier_spatial_le η hη w τ t hb).trans
    (mul_le_mul_of_nonneg_right he (ρ.scaled_multiplier_pos η w τ t y).le)

/-- A single mass-normalized moment right inverse works for both signs of every allowed
weight. Its stability constant is chosen before the physical meshes and weights. -/
theorem physical_load_right_inverse {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ (0:ℝ), ∀ (N : Fin d → ℕ) (h : ℝ), 0 < h →
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      let G := F.grid N
      ∀ (ρ : SpatialProfile (volume.restrict G.domain)),
      (∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain, |ρ.value x-ρ.value y| ≤ L*dist x y) →
      ∀ (w : TimeWeight) (τ t η : ℝ), |η| = 1 → h*w.q t ≤ 1 →
      let σ := (ρ.scaled η).multiplier w τ t
      ∀ f : CartesianInteriorIndex N → ℝ, G.moment (G.loadLift f) = f ∧
        σ.seminorm (G.loadLift f) ≤
          C * Real.sqrt (∑ i, G.mass (cartesianInteriorLatticeIndex N i) *
            (σ.value (G.node (cartesianInteriorLatticeIndex N i)) * f i)^2) := by
  obtain ⟨Q,hQ,HQ⟩ := F.meanWidth_bound
  let K := Real.exp (L*(d:ℝ))
  let M := Q^d * Fintype.card (Equiv.Perm (Fin d))
  have hM : 0 ≤ M := mul_nonneg (pow_nonneg (zero_le_one.trans hQ) _) (Nat.cast_nonneg _)
  refine ⟨Real.sqrt (K^2*(d+1:ℝ)^4*M), Real.sqrt_nonneg _, ?_⟩
  intro N h hh hmesh G ρ hρ w τ t η hη hm σ f
  have hmax (j) (k : Fin (G.count j)) : G.width j (k.val : ℤ) ≤ h := by
    rw [F.width_nat]
    exact hmesh j k
  refine ⟨G.moment_loadLift f, G.loadLift_weighted_bound σ _ f (Real.exp_nonneg _) hM ?_ ?_⟩
  · exact fun i _ hx => weight_on_loadSimplex G ρ hL hρ hh hmax w τ t η hη hm i hx
  · exact G.loadMass_le_volume (HQ N)

end Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily
