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

public import Papers.arxiv_2610_02983.Spatial.StretchedNodalMass
public import Papers.arxiv_2610_02983.Spatial.SimplexMassIntegral
import Papers.arxiv_2610_02983.Spatial.SimplicialProductResidual

/-! First moments of the actual P1 nodal hats on physical stretched tensor grids. -/
public noncomputable section

open MeasureTheory Finset Set
namespace Papers.arxiv_2610_02983.StretchedCartesian
variable {d : ℕ}
namespace TensorGrid
variable (G : TensorGrid d)

private theorem hat_cell_values (i : CartesianInteriorIndex G.count)
    (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    G.cellValues (fun j => if i = j then 1 else 0) b p k =
      if b = G.starOrigin i p k then 1 else 0 := by
  classical
  unfold cellValues nodalValue
  rw [sum_eq_single i]
  · simp [G.starOrigin_iff]
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

private theorem cell_representation (f : CartesianInteriorIndex G.count → ℝ)
    (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) :
    (G.reconstruction f : SpatialCoordinates d → ℝ) =ᵐ[volume.restrict
      (simplicialCell (G.cell b p).points)]
        simplexNodalInterpolant (G.cell b p) (G.cellValues f b p) := by
  let T := G.cell b p
  have hdom := G.partition.cell_measure_le_domain (openCoordinateBox_isOpen _ _)
    (openCoordinateBox_convex _ _) (b,p)
  have he := (G.partition.nodalLp_ae (openCoordinateBox_isOpen _ _).measurableSet
    G.partition_faceMatching (G.pointValues f)).filter_mono (ae_mono hdom)
  filter_upwards [he, ae_restrict_mem (simplicialCell_measurable T.points)] with x hx hc
  change G.reconstruction f x = _ at hx
  rw [hx, G.partition.nodalFunction_on_cell G.partition_faceMatching (G.pointValues f) (b,p) hc]
  change simplexNodalInterpolant T (fun k => G.pointValues f (T.points k)) x = _
  simp only [T, G.pointValues_at_vertex]

/-- Exact quadrature for an arbitrary affine test times the physical reconstructed hat. -/
theorem hat_affine_integral (i : CartesianInteriorIndex G.count)
    (P : SpatialCoordinates d →ᵃ[ℝ] ℝ) :
    (∫ x in G.domain, G.reconstruction (fun j => if i = j then 1 else 0) x * P x) =
      ∑ p, ∑ k, let T := G.cell (G.starOrigin i p k) p
        volume.real (simplicialCell T.points)/((d+1:ℝ)*(d+2)) *
          (P (T.points k) + ∑ l, P (T.points l)) := by
  classical
  let f (j : CartesianInteriorIndex G.count) : ℝ := if i = j then 1 else 0
  let H (x : SpatialCoordinates d) := G.reconstruction f x * P x
  have hin : Integrable H (volume.restrict G.domain) := by
    apply G.partition.integrable_of_cells
    rintro ⟨b,p⟩
    have h : IntegrableOn (fun x => simplexNodalInterpolant (G.cell b p) (G.cellValues f b p) x *
        P x) (simplicialCell (G.cell b p).points) :=
      ((simplexNodalInterpolant (G.cell b p)
        (G.cellValues f b p)).continuous_of_finiteDimensional.mul
      P.continuous_of_finiteDimensional).continuousOn.integrableOn_compact
      (simplicialCell_compact (G.cell b p).points)
    apply h.congr
    filter_upwards [G.cell_representation f b p] with x hx
    exact congrArg (· * P x) hx.symm
  let M (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) (k : Fin (d+1)) :=
    let T := G.cell b p
    volume.real (simplicialCell T.points)/((d+1:ℝ)*(d+2)) *
      (P (T.points k) + ∑ l, P (T.points l))
  have cell (b p) : (∫ x in simplicialCell (G.cell b p).points, H x) =
      ∑ k, if b = G.starOrigin i p k then M b p k else 0 := by
    let T := G.cell b p
    let c := G.cellValues f b p
    let e (k : Fin (d+1)) := P (T.points k)
    have h := integral_simplexNodalInterpolant_mul T c e
    calc
      _ = ∫ x in simplicialCell T.points, simplexNodalInterpolant T c x *
          simplexNodalInterpolant T e x := by
        apply integral_congr_ae
        filter_upwards [G.cell_representation f b p] with x hx
        rw [show simplexNodalInterpolant T e = P from simplexNodalInterpolant_reproduces T P]
        exact congrArg (· * P x) hx
      _ = _ := by
        rw [h, p1CoefficientForm, sum_mul, ← sum_add_distrib, mul_sum]
        apply sum_congr rfl
        intro k _
        change _ * (c k * e k + c k * ∑ l, e l) = _
        rw [← mul_add, show c k = _ from G.hat_cell_values i b p k]
        split <;> simp [M, e, T]
  change (∫ x in G.domain, H x) = ∑ p, ∑ k, M (G.starOrigin i p k) p k
  rw [G.partition.integral_eq_sum_cells (openCoordinateBox_isOpen _ _)
    (openCoordinateBox_convex _ _) _ hin, Fintype.sum_prod_type]
  change (∑ b, ∑ p, ∫ x in simplicialCell (G.cell b p).points, H x) = _
  simp_rw [cell]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp

/-- The centered coordinate first moment in the actual continuous L² reconstruction. -/
@[expose] def hatFirstMoment (i : CartesianInteriorIndex G.count) (r : Fin d) : ℝ :=
  ∫ x in G.domain, G.reconstruction (fun j => if i = j then 1 else 0) x *
    (x r - G.node (cartesianInteriorLatticeIndex G.count i) r)

/-- A vertex lies at one of the two ends of an axis-aligned physical edge. -/
@[expose] def vertexBit (p : Equiv.Perm (Fin d)) (r : Fin d) (k : Fin (d + 1)) : ℝ :=
  if (p r).val < k.val then 1 else 0

/-- The actual width on the side of an interior vertex selected by the incident simplex. -/
@[expose] def sideWidth (left right : Fin d → ℝ) (p : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) (r : Fin d) : ℝ := if (p r).val < k.val then left r else right r

private theorem actual_sideWidth (i : CartesianInteriorIndex G.count) (p : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) (r : Fin d) :
    let a := cartesianInteriorLatticeIndex G.count i
    G.width r (G.cellIndex (G.starOrigin i p k) r) =
      sideWidth (fun j => G.width j (a j-1)) (fun j => G.width j (a j)) p k r := by
  intro a
  simp [cellIndex, starOrigin, sideWidth, a, cartesianInteriorLatticeIndex]
  split_ifs <;> simp

private theorem physical_vertex_arm (i : CartesianInteriorIndex G.count) (p : Equiv.Perm (Fin d))
    (k l : Fin (d + 1)) (r : Fin d) :
    let b := G.starOrigin i p k
    let a := cartesianInteriorLatticeIndex G.count i
    (G.cell b p).points l r - G.node a r =
      (vertexBit p r l - vertexBit p r k) * G.width r (G.cellIndex b r) := by
  intro b a
  have hv (j : Fin (d+1)) : (G.cell b p).points j r =
      G.coord r (G.cellIndex b r) + vertexBit p r j * G.width r (G.cellIndex b r) := by
    rw [G.cell_vertex]
    change G.coord r (G.cellIndex b r + if (p r).val < j.val then 1 else 0) = _
    dsimp only [vertexBit]
    split <;> simp [width]
  have hc : (G.cell b p).points k = G.node a := by
    rw [G.cell_vertex]
    exact congrArg G.node ((G.starOrigin_iff i p k b).mpr rfl).symm
  rw [← hc, hv l, hv k]
  ring

/-- The centered coordinate first moment is the sum of the true cell volumes
times their signed vertex displacements, with the exact simplex mass factor. -/
theorem hatFirstMoment_assembly (i : CartesianInteriorIndex G.count) (r : Fin d) :
    let a := cartesianInteriorLatticeIndex G.count i
    let left := fun j => G.width j (a j-1)
    let right := fun j => G.width j (a j)
    G.hatFirstMoment i r = ∑ p, ∑ k, ∑ l : Fin (d+1),
      (vertexBit p r l-vertexBit p r k) *
        (starProduct left right (p,k) * sideWidth left right p k r) /
        ((Fintype.card (Equiv.Perm (Fin d)) : ℝ)*(d+1)*(d+2)) := by
  intro a left right
  let P : SpatialCoordinates d →ᵃ[ℝ] ℝ :=
    (EuclideanSpace.proj r).toLinearMap.toAffineMap - AffineMap.const ℝ _ (G.node a r)
  have he : G.hatFirstMoment i r = _ := G.hat_affine_integral i P
  rw [he]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro k _
  let b := G.starOrigin i p k
  let T := G.cell b p
  have hp (l : Fin (d+1)) : P (T.points l) =
      (vertexBit p r l-vertexBit p r k) * sideWidth left right p k r :=
    (G.physical_vertex_arm i p k l r).trans (congrArg (_*·) (G.actual_sideWidth i p k r))
  have hprod : (∏ j, G.width j (G.cellIndex b j)) = starProduct left right (p,k) :=
    prod_congr rfl fun j _ => G.actual_sideWidth i p k j
  change volume.real (simplicialCell T.points)/_ * (P (T.points k)+∑ l, P (T.points l)) = _
  simp_rw [hp]
  rw [sub_self, zero_mul, zero_add, mul_sum]
  apply sum_congr rfl
  intro l _
  change volume.real (simplicialCell (G.cell b p).points)/_ * _ = _
  rw [cell, cartesianKuhnSimplex_volume, hprod]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The genuine Bochner vector first moment of the reconstructed nodal hat. -/
@[expose] def hatVectorMoment (i : CartesianInteriorIndex G.count) : SpatialCoordinates d :=
  ∫ x in G.domain, G.reconstruction (fun j => if i = j then 1 else 0) x •
    (x - G.node (cartesianInteriorLatticeIndex G.count i))

/-- The centered vector integrand is integrable on every physical cell and on the whole box. -/
theorem hatVectorMoment_integrable (i : CartesianInteriorIndex G.count) :
    Integrable (fun x => G.reconstruction (fun j => if i = j then 1 else 0) x •
      (x - G.node (cartesianInteriorLatticeIndex G.count i))) (volume.restrict G.domain) := by
  let f (j : CartesianInteriorIndex G.count) : ℝ := if i = j then 1 else 0
  let a := G.node (cartesianInteriorLatticeIndex G.count i)
  apply G.partition.integrable_of_cells
  rintro ⟨b,p⟩
  have he : IntegrableOn (fun x : SpatialCoordinates d =>
      simplexNodalInterpolant (G.cell b p) (G.cellValues f b p) x • (x-a))
      (simplicialCell (G.cell b p).points) :=
    ((simplexNodalInterpolant _ _).continuous_of_finiteDimensional.smul
      (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
      (simplicialCell_compact _)
  apply he.congr
  filter_upwards [G.cell_representation f b p] with x hx
  exact congrArg (· • (x-a)) hx.symm

/-- Coordinate evaluation of the Bochner integral agrees with the scalar first moment. -/
theorem hatVectorMoment_apply (i : CartesianInteriorIndex G.count) (r : Fin d) :
    G.hatVectorMoment i r = G.hatFirstMoment i r :=
  ((EuclideanSpace.proj r).integral_comp_comm (G.hatVectorMoment_integrable i)).symm

end TensorGrid
private theorem mul_step_error {P x A t : ℝ} (hA : 1 ≤ A) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (hx : |x| ≤ t) (hP : |P - 1| ≤ A * t) :
    |(1+x)*P-1| ≤ (3*A)*t := by
  have hcoef : |1+x| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  calc
    _ = |(1+x)*(P-1)+x| := congrArg abs (by ring)
    _ ≤ |1+x| * |P-1|+|x| := by simpa only [abs_mul] using abs_add_le ((1+x)*(P-1)) x
    _ ≤ 2*(A*t)+t := add_le_add (mul_le_mul hcoef hP (abs_nonneg _) (by norm_num)) hx
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hA ht]

private theorem product_linear_error {ι : Type*} (s : Finset ι) (u : ι → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hu : ∀ j, |u j| ≤ t) :
    |(∏ j ∈ s, (1+u j))-1| ≤ 3^s.card*t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ht
  | @insert j s hj ih =>
    simpa only [prod_insert hj, card_insert_of_notMem hj, pow_succ'] using
      mul_step_error (one_le_pow₀ (by norm_num : 1 ≤ (3:ℝ))) ht ht1 (hu j) ih

open TensorGrid in
private theorem first_volume_arm_error (left right : Fin d → ℝ) (hL : ∀ j, 0 < left j)
    (hR : ∀ j, 0 < right j) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hgap : ∀ j, |right j - left j| / (right j + left j) ≤ t)
    (p : Equiv.Perm (Fin d)) (k : Fin (d + 1)) (r : Fin d) :
    let A := fun j => (left j+right j)/2
    let M := ∏ j, A j
    |starProduct left right (p,k)*sideWidth left right p k r-M*A r| ≤
      3^(d+1)*t*(M*A r) := by
  intro A M
  let u (j : Fin d) := (right j-left j)/(right j+left j)
  let s (j : Fin d) := if (p j).val < k.val then -u j else u j
  have hs (j) : |s j| ≤ t := by
    have H : |u j| ≤ t := by simpa [u, abs_div, abs_of_pos (add_pos (hR j) (hL j))] using hgap j
    dsimp [s]
    split <;> simpa using H
  have hA (j) : 0 ≤ A j := div_nonneg (add_pos (hL j) (hR j)).le (by norm_num)
  have hM : 0 ≤ M*A r := mul_nonneg (prod_nonneg fun j _ => hA j) (hA r)
  have he (j) : sideWidth left right p k j = A j*(1+s j) := by
    have hn := (add_pos (hR j) (hL j)).ne'
    dsimp only [sideWidth, A, s, u]
    split <;> field_simp <;> ring
  have hp : starProduct left right (p,k) = M*(∏ j, (1+s j)) := by
    change (∏ j, sideWidth left right p k j) = _
    simp_rw [he]
    rw [prod_mul_distrib]
  have hq := mul_step_error (P := ∏ j, (1+s j)) (A := (3:ℝ)^d)
    (one_le_pow₀ (by norm_num)) ht ht1 (hs r)
    (by simpa using product_linear_error Finset.univ s ht ht1 hs)
  rw [hp, he]
  calc
    _ = |((1+s r)*(∏ j, (1+s j))-1)*(M*A r)| := congrArg abs (by ring)
    _ = |(1+s r)*(∏ j, (1+s j))-1| * (M*A r) := by rw [abs_mul, abs_of_nonneg hM]
    _ ≤ _ := by simpa only [pow_succ'] using mul_le_mul_of_nonneg_right hq hM

namespace TensorGrid
variable (G : TensorGrid d)

private theorem first_moment_from_contrast (i : CartesianInteriorIndex G.count) (r : Fin d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    let a := cartesianInteriorLatticeIndex G.count i
    let L := fun j => G.width j (a j-1)
    let R := fun j => G.width j (a j)
    (∀ j, 0 < L j) → (∀ j, 0 < R j) →
    (∀ j, |R j-L j|/(R j+L j) ≤ t) →
      |G.hatFirstMoment i r| ≤
        ((Fintype.card (Equiv.Perm (Fin d)) : ℝ)*(d+1)^2) *
          (3^(d+1)*t*(G.mass a * G.meanWidth a r)) := by
  intro a L R hl hr hgap
  let n : ℝ := Fintype.card (Equiv.Perm (Fin d))
  let D := n*((d:ℝ)+1)*((d:ℝ)+2)
  have hn : 1 ≤ n := by
    dsimp only [n]
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin d))
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hn (by linarith [Nat.cast_nonneg (α := ℝ) d]))
    (by linarith [Nat.cast_nonneg (α := ℝ) d])
  let A := G.mass a*G.meanWidth a r
  let W (p : Equiv.Perm (Fin d)) (k : Fin (d+1)) := starProduct L R (p,k)*sideWidth L R p k r
  let B := 3^(d+1)*t*A
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by positivity) ht)
    (mul_nonneg (G.mass_pos i).le (G.meanWidth_pos i r).le)
  have hW (p k) : |W p k-A| ≤ B := first_volume_arm_error L R hl hr ht ht1 hgap p k r
  let s (p : Equiv.Perm (Fin d)) (k l : Fin (d+1)) := vertexBit p r l-vertexBit p r k
  have hs (p k l) : |s p k l| ≤ 1 := by dsimp [s,vertexBit]; split_ifs <;> norm_num
  have hz (p : Equiv.Perm (Fin d)) : (∑ k, ∑ l, s p k l * A / D) = 0 := by
    simp only [s, sub_mul, sub_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum]
    ring
  have he (p : Equiv.Perm (Fin d)) : (∑ k, ∑ l, s p k l * W p k / D) =
      ∑ k, ∑ l, s p k l * (W p k-A)/D := by
    simp_rw [mul_sub, sub_div, sum_sub_distrib]
    rw [hz, sub_zero]
  have hlocal (p k l) : |s p k l*(W p k-A)/D| ≤ B := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hD), abs_mul]
    apply (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hD).trans
    exact (mul_le_mul (hs p k l) (hW p k) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  rw [G.hatFirstMoment_assembly]
  change |∑ p, ∑ k, ∑ l, s p k l * W p k/D| ≤ _
  simp_rw [he]
  calc
    _ ≤ ∑ p, ∑ k, ∑ l, B := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => hlocal p k l)))
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
      ring

end TensorGrid

namespace ChartFamily
variable (F : ChartFamily d)

/-- Every centered coordinate of the physical hat has normalized first moment O(h²),
with a single constant for the whole chart family, all interior nodes, and all axes. -/
theorem physical_hat_first_moment :
    ∃ C ≥ (0:ℝ), ∀ (N : Fin d → ℕ) (h : ℝ), 0 ≤ h →
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      ∀ (i : CartesianInteriorIndex N) (r : Fin d),
        let G := F.grid N
        let m := G.mass (cartesianInteriorLatticeIndex N i)
        |G.hatFirstMoment i r| ≤ C*h^2*m := by
  classical
  choose K hK Hg using fun j => adjacent_step_relative (F.smooth j) F.lower_pos (F.lower_bound j)
  let B := ∑ j, K j
  have hB : 0 ≤ B := sum_nonneg fun j _ => hK j
  let A : ℝ := (Fintype.card (Equiv.Perm (Fin d)) : ℝ)*((d:ℝ)+1)^2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A*(3^(d+1)*B), by positivity, ?_⟩
  intro N h hh hmesh i r G m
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
  have hnear := G.first_moment_from_contrast i r ht (min_le_left _ _) hl hr hgap
  apply hnear.trans
  have hm : 0 ≤ m := (G.mass_pos i).le
  have havg : G.meanWidth a r ≤ h := by
    have h1 := hmesh r ⟨k r, by have := hk r; omega⟩
    have h2 := hmesh r ⟨k r+1, by have := hk r; omega⟩
    change (left r+right r)/2 ≤ h
    rw [hleft,hright]
    linarith
  have hs := mul_le_mul (min_le_right 1 (B*h)) havg (G.meanWidth_pos i r).le (mul_nonneg hB hh)
  change A*(3^(d+1)*t*(m*G.meanWidth a r)) ≤ _
  calc
    _ = (A*3^(d+1)*m)*(t*G.meanWidth a r) := by ring
    _ ≤ (A*3^(d+1)*m)*((B*h)*h) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- The normalized vector first moment of the actual centered interior hat is O(h²). -/
theorem physical_hat_vector_moment :
    ∃ C ≥ (0:ℝ), ∀ (N : Fin d → ℕ) (h : ℝ), 0 ≤ h →
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      ∀ i : CartesianInteriorIndex N, let G := F.grid N
        ‖G.hatVectorMoment i‖ ≤ C*h^2*G.mass (cartesianInteriorLatticeIndex N i) := by
  obtain ⟨C,hC,HC⟩ := F.physical_hat_first_moment
  refine ⟨Real.sqrt d*C, mul_nonneg (Real.sqrt_nonneg _) hC, ?_⟩
  intro N h hh hmesh i G
  let B := C*h^2*G.mass (cartesianInteriorLatticeIndex N i)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC (sq_nonneg _)) (G.mass_pos i).le
  have hv (r : Fin d) : |G.hatVectorMoment i r| ≤ B :=
    (congrArg abs (G.hatVectorMoment_apply i r)).le.trans (HC N h hh hmesh i r)
  have hs : ‖G.hatVectorMoment i‖^2 ≤ (d:ℝ)*B^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _r : Fin d, B^2 := sum_le_sum fun r _ => by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr (hv r)
      _ = _ := by simp
  have he : (Real.sqrt d*B)^2 = (d:ℝ)*B^2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  apply ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg (d:ℝ)) hB)).mp
    (hs.trans_eq he.symm)).trans_eq
  dsimp only [B]
  ring

end ChartFamily

end Papers.arxiv_2610_02983.StretchedCartesian
