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
public import Papers.arxiv_2610_02983.Spatial.StretchedStiffnessDefect

/-! Physical hat masses on the vertex stars of a stretched finite Kuhn mesh. -/
public noncomputable section

open MeasureTheory Finset Set
namespace Papers.arxiv_2610_02983.StretchedCartesian
variable {d : ℕ}
namespace TensorGrid
variable (G : TensorGrid d)

/-- The true cell origin for a given vertex, axis ordering and vertex position. -/
@[expose] def starOrigin (i : CartesianInteriorIndex G.count) (p : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) (j : Fin d) : Fin (G.count j) :=
  ⟨(i j).val + if (p j).val < k.val then 0 else 1, by
    have hi := (i j).isLt
    change (i j).val < G.count j - 1 at hi
    split <;> omega⟩

/-- Each interior node occurs in precisely the prescribed box for this order and position. -/
theorem starOrigin_iff (i : CartesianInteriorIndex G.count) (p : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) (b : ∀ j, Fin (G.count j)) :
    cartesianInteriorLatticeIndex G.count i = kuhnVertexIndex (G.cellIndex b) p.symm k ↔
      b = G.starOrigin i p k := by
  constructor
  · intro he
    funext j
    apply Fin.ext
    have hj := congrFun he j
    simp only [cartesianInteriorLatticeIndex, kuhnVertexIndex, Equiv.symm_symm, cellIndex] at hj
    change (b j).val = (i j).val + if (p j).val < k.val then 0 else 1
    split_ifs at hj ⊢ <;> omega
  · rintro rfl
    funext j
    simp only [cartesianInteriorLatticeIndex, kuhnVertexIndex, Equiv.symm_symm, cellIndex,
      starOrigin]
    split_ifs <;> push_cast <;> omega

/-- The actual integrated physical nodal hat. -/
@[expose] def hatMass (i : CartesianInteriorIndex G.count) : ℝ :=
  ∫ x in G.domain, G.reconstruction (fun j => if i = j then 1 else 0) x

private theorem local_hat_integral (i : CartesianInteriorIndex G.count)
    (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) :
    (∫ x in simplicialCell (G.cell b p).points,
      G.reconstruction (fun j => if i = j then 1 else 0) x) =
      ∑ k : Fin (d+1), if b = G.starOrigin i p k then
        volume.real (simplicialCell (G.cell b p).points)/(d+1:ℝ) else 0 := by
  let f (j : CartesianInteriorIndex G.count) : ℝ := if i = j then 1 else 0
  let T := G.cell b p
  let μ := volume.restrict (simplicialCell T.points)
  have hdom := G.partition.cell_measure_le_domain (openCoordinateBox_isOpen _ _)
    (openCoordinateBox_convex _ _) (b,p)
  have he := (G.partition.nodalLp_ae (openCoordinateBox_isOpen _ _).measurableSet
    G.partition_faceMatching (G.pointValues f)).filter_mono (ae_mono hdom)
  have hrep : (G.reconstruction f : SpatialCoordinates d → ℝ) =ᵐ[μ]
      fun x => ∑ k, G.cellValues f b p k * simplexBarycentric T k x := by
    filter_upwards [he, ae_restrict_mem (simplicialCell_measurable T.points)] with x hx hc
    change G.reconstruction f x = _ at hx
    rw [hx, G.partition.nodalFunction_on_cell G.partition_faceMatching (G.pointValues f) (b,p) hc]
    change simplexNodalInterpolant T (fun k => G.pointValues f (T.points k)) x = _
    simp only [T, simplexNodalInterpolant_apply, G.pointValues_at_vertex]
  change (∫ x, G.reconstruction f x ∂μ) = _
  rw [integral_congr_ae hrep, integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    change (∫ x in simplicialCell T.points, G.cellValues f b p k * simplexBarycentric T k x) = _
    rw [integral_const_mul, integral_simplexBarycentric]
    have hval : G.cellValues f b p k = if b = G.starOrigin i p k then 1 else 0 := by
      classical
      unfold cellValues nodalValue
      rw [sum_eq_single i]
      · simp [f, G.starOrigin_iff]
      · intro j _ hji
        simp [f, Ne.symm hji]
      · simp
    rw [hval]
    split <;> simp [T]
  · intro k _
    exact (continuous_const.mul (simplexBarycentric T k).continuous_of_finiteDimensional)
      |>.continuousOn.integrableOn_compact (simplicialCell_compact _)

/-- The integrated nodal hat equals the sum of the actual incident simplex volumes
divided by the number of its vertices, including for nodes next to the boundary. -/
theorem hatMass_assembly (i : CartesianInteriorIndex G.count) :
    G.hatMass i = ∑ p : Equiv.Perm (Fin d), ∑ k : Fin (d+1),
      volume.real (simplicialCell (G.cell (G.starOrigin i p k) p).points)/(d+1:ℝ) := by
  classical
  let u := G.reconstruction (fun j => if i = j then 1 else 0)
  have hu : Integrable u (volume.restrict G.domain) := (Lp.memLp u).integrable (by norm_num)
  rw [hatMass, G.partition.integral_eq_sum_cells (openCoordinateBox_isOpen _ _)
    (openCoordinateBox_convex _ _) _ hu, Fintype.sum_prod_type]
  change (∑ b, ∑ p, ∫ x in simplicialCell (G.cell b p).points, u x) = _
  simp_rw [show ∀ b p, (∫ x in simplicialCell (G.cell b p).points, u x) = _ from
    fun b p => G.local_hat_integral i b p]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp

/-- The normalized star sum has one summand for each ordering and each position of
the interior node among the vertices of an incident simplex. -/
@[expose] def starProduct (left right : Fin d → ℝ) (v : Equiv.Perm (Fin d) × Fin (d + 1)) : ℝ :=
  ∏ j, if (v.1 j).val < v.2.val then left j else right j

/-- The integrated hat mass is the arithmetic average of the incident box volumes. -/
theorem hatMass_eq_starAverage (i : CartesianInteriorIndex G.count) :
    let a := cartesianInteriorLatticeIndex G.count i
    G.hatMass i =
      (∑ v, starProduct (fun j => G.width j (a j-1)) (fun j => G.width j (a j)) v) /
        Fintype.card (Equiv.Perm (Fin d) × Fin (d+1)) := by
  intro a
  have he (p : Equiv.Perm (Fin d)) (k : Fin (d+1)) :
      (∏ j, G.width j (G.cellIndex (G.starOrigin i p k) j)) =
        starProduct (fun j => G.width j (a j-1)) (fun j => G.width j (a j)) (p,k) := by
    apply prod_congr rfl
    intro j _
    simp [cellIndex, starOrigin, a, cartesianInteriorLatticeIndex]
    split_ifs <;> simp
  rw [G.hatMass_assembly, Fintype.sum_prod_type]
  simp only [cell, cartesianKuhnSimplex_volume, he, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, sum_mul,
    mul_inv_rev,
    mul_assoc, mul_comm ((d:ℝ)+1)⁻¹]

end TensorGrid

open TensorGrid in
private theorem starAverage_defect (left right : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hL : ∀ j, 0 < left j) (hR : ∀ j, 0 < right j)
    (hgap : ∀ j, |right j - left j| / (right j + left j) ≤ t) :
    let M := ∏ j, (left j+right j)/2
    |(∑ v, starProduct left right v) / Fintype.card (Equiv.Perm (Fin d) × Fin (d+1)) - M| ≤
      3^d*t^2*M := by
  classical
  intro M
  let I := Equiv.Perm (Fin d) × Fin (d+1)
  let flip (v : I) : I := (v.1.trans Fin.revPerm, v.2.rev)
  have hi : Function.Involutive flip := by
    rintro ⟨p,k⟩
    apply Prod.ext
    · exact Equiv.ext fun j => Fin.rev_rev (p j)
    · exact Fin.rev_rev k
  let n : ℝ := Fintype.card I
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast (Fintype.card_pos (α := I))
  let u (j : Fin d) := (right j-left j)/(right j+left j)
  have hu (j) : |u j| ≤ t := by
    simpa [u, abs_div, abs_of_pos (add_pos (hR j) (hL j))] using hgap j
  let W (v : I) := ∏ j, (1 + if (v.1 j).val < v.2.val then -u j else u j)
  have hlocal (v : I) : starProduct left right v = M*W v := by
    dsimp only [starProduct, M, W]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    have hz := (add_pos (hR j) (hL j)).ne'
    dsimp only [u]
    split <;> field_simp <;> ring
  have hpair (v : I) : |(W v + W (flip v))/2 - 1| ≤ 3^d*t^2 := by
    let s (j : Fin d) := if (v.1 j).val < v.2.val then -u j else u j
    have hs (j) : |s j| ≤ t := by dsimp [s]; split <;> simpa using hu j
    have rev : W (flip v) = ∏ j, (1-s j) := by
      apply prod_congr rfl
      intro j _
      change (1 + if (v.1 j).rev.val < v.2.rev.val then -u j else u j) = 1-s j
      have hj := (v.1 j).isLt
      have hk := v.2.isLt
      dsimp only [s]
      simp only [Fin.val_rev]
      split_ifs <;> first | omega | ring
    rw [rev]
    simpa only [card_univ, Fintype.card_fin] using opposite_width_products Finset.univ s ht ht1
      (fun j _ => hs j)
  have hsum : (∑ v, W (flip v)) = ∑ v, W v :=
    Fintype.sum_equiv (hi.toPerm flip) _ _ fun _ => rfl
  let D (v : I) := (W v+W (flip v))/2-1
  have hid : (∑ v, D v) = (∑ v, W v)-n := by
    simp only [D, div_eq_mul_inv, sum_sub_distrib, ← sum_mul, sum_add_distrib, hsum,
      sum_const, card_univ, nsmul_eq_mul, mul_one, n]
    ring
  have hbound : |(∑ v, W v)/n-1| ≤ 3^d*t^2 := by
    rw [show (∑ v, W v)/n-1 = (∑ v, D v)/n by rw [hid]; field_simp,
      abs_div, abs_of_pos hn]
    apply (div_le_iff₀ hn).2
    calc
      _ ≤ ∑ v, |D v| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : I, 3^d*t^2 := sum_le_sum fun v _ => hpair v
      _ = _ := by simp [n, mul_comm]
  have hM : 0 ≤ M := prod_nonneg fun j _ => div_nonneg (add_pos (hL j) (hR j)).le (by norm_num)
  have hform : (∑ v, starProduct left right v)/n-M = ((∑ v, W v)/n-1)*M := by
    simp_rw [hlocal]
    rw [← mul_sum]
    ring
  change |(∑ v, starProduct left right v)/n-M| ≤ _
  rw [hform, abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right hbound hM

namespace ChartFamily
variable (F : ChartFamily d)

/-- On every finite chart-generated mesh, the true integrated hat mass differs from
the conservative physical dual-cell mass by a uniformly quadratic relative error. -/
theorem physical_hat_mass_defect :
    ∃ C ≥ (0:ℝ), ∀ (N : Fin d → ℕ) (h : ℝ), 0 ≤ h →
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      ∀ i : CartesianInteriorIndex N,
        let G := F.grid N
        let m := G.mass (cartesianInteriorLatticeIndex N i)
        |G.hatMass i - m| ≤ C*h^2*m := by
  classical
  choose K hK Hg using fun j => adjacent_step_relative (F.smooth j) F.lower_pos (F.lower_bound j)
  let B := ∑ j, K j
  have hB : 0 ≤ B := sum_nonneg fun j _ => hK j
  refine ⟨3^d*B^2, by positivity, ?_⟩
  intro N h hh hmesh i G m
  let a := cartesianInteriorLatticeIndex N i
  let left (j : Fin d) := G.width j (a j-1)
  let right (j : Fin d) := G.width j (a j)
  let k (j : Fin d) := (i j).val
  have hk (j) : k j+2 ≤ N j := by have := (i j).isLt; dsimp [k]; omega
  have hleft (j : Fin d) : left j = step (F.coord j) (N j) (k j) := by
    dsimp only [left, a, cartesianInteriorLatticeIndex]
    rw [add_sub_cancel_right, F.width_nat]
  have hright (j : Fin d) : right j = step (F.coord j) (N j) (k j+1) := by
    change (F.grid N).width j (((i j).val : ℤ)+1) = _
    exact F.width_nat N j (k j+1)
  have hpos (j : Fin d) (r : ℕ) (hr : r < N j) : 0 < step (F.coord j) (N j) r := by
    have hn : (0:ℝ) < N j := by exact_mod_cast (by omega : 0 < N j)
    exact (div_pos F.lower_pos hn).trans_le (step_lower (F.smooth j) (F.lower_bound j) hr)
  have hl (j) : 0 < left j := (hleft j).symm ▸ hpos j _ (by have := hk j; omega)
  have hr (j) : 0 < right j := (hright j).symm ▸ hpos j _ (by have := hk j; omega)
  let t := min 1 (B*h)
  have ht : 0 ≤ t := le_min zero_le_one (mul_nonneg hB hh)
  have hgap (j) : |right j-left j|/(right j+left j) ≤ t := by
    refine le_min ((div_le_one (add_pos (hr j) (hl j))).2 (abs_le.mpr ⟨?_, ?_⟩)) ?_
    · linarith only [hr j]
    · linarith only [hl j]
    · rw [hleft, hright]
      have hsum : K j ≤ B := single_le_sum (fun l _ => hK l) (Finset.mem_univ j)
      exact (Hg j (N j) (k j) (hk j) h (hmesh j ⟨k j, by have := hk j; omega⟩)).trans
        (mul_le_mul_of_nonneg_right hsum hh)
  have hstar := starAverage_defect left right ht (min_le_left _ _) hl hr hgap
  change |G.hatMass i-m| ≤ _
  have he : G.hatMass i = (∑ v, TensorGrid.starProduct left right v) /
      Fintype.card (Equiv.Perm (Fin d) × Fin (d+1)) := G.hatMass_eq_starAverage i
  apply (congrArg (fun z => |z-m|) he).le.trans
  apply hstar.trans
  change 3^d*t^2*m ≤ (3^d*B^2)*h^2*m
  apply mul_le_mul_of_nonneg_right _ (G.mass_pos i).le
  have hsq := (sq_le_sq₀ ht (mul_nonneg hB hh)).mpr (min_le_right 1 (B*h))
  apply (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (3:ℝ)^d)).trans_eq
  ring

end ChartFamily

end Papers.arxiv_2610_02983.StretchedCartesian
