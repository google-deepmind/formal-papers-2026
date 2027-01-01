/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Compact
public import Papers.HeineShephard.PlanarRealization.Code
public import Papers.HeineShephard.VolumePolynomial.BalancedEdgeBody

namespace Papers.HeineShephard

/-! # Edge codes and genuine Lebesgue mixed areas

The ambient plane is ℝ × ℝ with product Lebesgue measure. We use the
first-variation representation from the earlier volume-polynomial
development. It is tested against **every** compact convex body and
constructed there from the facet formula, including the inverse construction
of a convex body from any finite family of balanced edge vectors.
-/

@[expose] public section Geometry
noncomputable section
open Finset MeasureTheory
open VolumePolynomials VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarCorner VolumePolynomials.PlanarEdges
open scoped Pointwise
namespace Planar

/-- Convex body in the plane of real pairs. -/
abbrev PlanarBody := ConvexBody Point
/-- Family of n planar convex bodies. -/
abbrev Tuple (n : ℕ) := Fin n → PlanarBody

variable {n s t : ℕ} {B : Mat n} {ι : Type*} [Fintype ι]

/-- Matrix of pairwise mixed areas of the family. -/
def mixedMatrix (K : Tuple n) : Mat n :=
  Matrix.of fun i j => mixedArea volume (K i) (K j)

theorem mixedMatrix_apply (K : Tuple n) (i j : Fin n) :
    mixedMatrix K i j = mixedArea volume (K i) (K j) := rfl

theorem mixedMatrix_symm (K : Tuple n) : (mixedMatrix K).IsSymm :=
  Matrix.ext fun _ _ => mixedArea_symm _ _ _

theorem represented_matrix {K : Tuple n} {e : Code n ι} (hr : ∀ i, Represents (K i) (e i)) :
    mixedMatrix K = edgeMatrix e := by
  ext i j
  have h := (hr i).mixedArea_identity (hr j)
  have hi := (hr i).total_variation
  have hj := (hr j).total_variation
  have hp : (∑ u, ∑ v, overlap (e i u) (e j v)) = cornerPairing (e i) (e j) := by
    simp only [cornerPairing, pairKernel_eq_min, overlap]
  rw [mixedMatrix_apply, edgeMatrix_apply, hi.1, hi.2, hj.1, hj.2, hp]
  linarith

private theorem equal_signed_parts (f : ι → ℝ) (hf : ∑ i, f i = 0) :
    (∑ i, max (-(f i)) 0) = ∑ i, max (f i) 0 := by
  have hid (i : ι) : max (-(f i)) 0 = max (f i) 0 - f i := by
    rcases le_total 0 (f i) with h | h
    · rw [max_eq_right (neg_nonpos.mpr h), max_eq_left h, sub_self]
    · rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h, zero_sub]
  simp_rw [hid, sum_sub_distrib, hf, sub_zero]

theorem Balanced.realize {e : Code n ι} (he : Balanced e) :
    ∃ K : Tuple n, (∀ i, Represents (K i) (e i)) ∧ mixedMatrix K = edgeMatrix e := by
  have hk (i : Fin n) : ∃ P : PlanarBody, Represents P (e i) := by
    obtain ⟨P, hP, _, _⟩ := exists_body_of_balanced_edges (e i) rfl
      (equal_signed_parts _ (he i).1) rfl (equal_signed_parts _ (he i).2)
    exact ⟨P, hP⟩
  choose K hK using hk
  exact ⟨K, hK, represented_matrix hK⟩

theorem Boundary.realize (P : Boundary B s t) :
    ∃ K : Tuple n, (∀ i, Represents (K i) (edgeFamily P.lo P.hi i)) ∧ mixedMatrix K = B := by
  obtain ⟨K, hK, hM⟩ := P.balanced.realize
  exact ⟨K, hK, hM.trans P.edgeMatrix_eq⟩

end Planar

end
end Geometry

/-! # Orientation-preserving changes of coordinates

The determinant factor in the mixed areas equals the factor transforming
the rotated edge covectors. A common determinant-one shear therefore
removes vertical edges from any finite tuple without changing the target.
-/

@[expose] public section Frame
noncomputable section
open Finset MeasureTheory
open VolumePolynomials VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarCorner VolumePolynomials.PlanarEdges
open scoped Pointwise
namespace Planar

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Continuous linear map with the two specified frame vectors as columns. -/
def frame (v w : Point) : Point →L[ℝ] Point := (frameMap v w).toContinuousLinearMap

theorem frame_apply (v w x : Point) : frame v w x = x.1 • v + x.2 • w := rfl

theorem frame_det (v w : Point) :
    LinearMap.det (frame v w).toLinearMap = determinant v w := frameMap_det v w

theorem normal_frame (v w e x : Point) :
    normal (frame v w e) (frame v w x) = determinant v w * normal e x := by
  simp only [normal_apply, frame_apply, determinant, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem represents_frame {P : PlanarBody} {e : ι → Point} (hP : Represents P e)
    (v w : Point) (h : 0 < determinant v w) :
    Represents (mapBody (frame v w) P) (fun u => frame v w (e u)) := by
  let F := frame v w
  let L := (F.toLinearMap.equivOfDetNeZero ((frame_det v w).trans_ne h.ne')).toContinuousLinearEquiv
  let G := L.symm.toContinuousLinearMap
  have hFG (x : Point) : F (G x) = x := L.apply_symm_apply x
  have hinv (A : PlanarBody) : mapBody F (mapBody G A) = A := by
    apply ConvexBody.ext
    simp only [coe_mapBody, Set.image_image, hFG]
    exact Set.image_id _
  have hn (x : Point) : determinant v w • (normal x).comp G = normal (F x) := by
    apply ContinuousLinearMap.ext
    intro y
    change determinant v w * normal x (G y) = normal (F x) y
    exact (normal_frame v w x (G y)).symm.trans (congrArg (normal (F x)) (hFG y))
  intro A
  have hm := mixedArea_mapBody F (mapBody G A) P
  rw [hinv, show LinearMap.det F.toLinearMap = determinant v w from frame_det v w,
    abs_of_pos h] at hm
  rw [hm, mul_left_comm, hP, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [support_mapBody, ← support_smul_functional _ _ h.le, hn]

theorem generic_shear {r : Fin n → ℕ} (e : ∀ i, Fin (r i) → Point) :
    ∃ a : ℝ, ∀ i u, (frame (1,0) (a,1) (e i u)).1 = 0 →
      frame (1,0) (a,1) (e i u) = 0 := by
  let bad : (Σ i, Fin (r i)) → ℝ := fun p => -(e p.1 p.2).1 / (e p.1 p.2).2
  obtain ⟨a, ha⟩ := (Set.finite_range bad).exists_notMem
  refine ⟨a, fun i u hx => ?_⟩
  apply Prod.ext hx
  simp only [frame_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one] at hx
  simp only [frame_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, zero_add,
    Prod.snd_zero]
  by_contra hy
  apply ha
  refine ⟨⟨i, u⟩, ?_⟩
  apply (div_eq_iff hy).mpr
  linarith

/-- Pass from arbitrary finite edge representations to representations with
no nonzero vertical vector. The index lengths may vary across bodies. -/
theorem represented_no_vertical (K : Tuple n)
    (hr : ∀ i, ∃ r : ℕ, ∃ e : Fin r → Point, Represents (K i) e) :
    ∃ Q : Tuple n, mixedMatrix Q = mixedMatrix K ∧
      ∃ r : Fin n → ℕ, ∃ e : ∀ i, Fin (r i) → Point, (∀ i, Represents (Q i) (e i)) ∧
        ∀ i u, (e i u).1 = 0 → e i u = 0 := by
  choose r e he using hr
  obtain ⟨a, ha⟩ := generic_shear e
  have hd : determinant (1,0) (a,1) = 1 := by simp [determinant]
  let L := frame (1,0) (a,1)
  refine ⟨fun i => mapBody L (K i), ?_, r, fun i u => L (e i u), fun i =>
    represents_frame (he i) _ _ (by rw [hd]; exact one_pos), ha⟩
  ext i j
  simp only [mixedMatrix_apply, mixedArea_mapBody, L, frame_det, hd, abs_one, one_mul]

end Planar

end
end Frame

/-! # Uniform boundedness after width normalization

Normalize the total horizontal width to one. On each track subtract its
average slope before the vertical rescaling. The two shifts have opposite
signs because of closure. The triangle inequality bounds the new vertical
components directly by the sum of pairwise slope distances. In particular
compactification does not need any lower bound for the individual areas.
-/

@[expose] public section Normalize
noncomputable section
open Finset
namespace Planar

variable {n k s t : ℕ} {m : Vec n} {B : Mat n}

/-- Sum of all entries of the mixed-area matrix. -/
def mass (B : Mat n) : ℝ := ∑ i, ∑ j, B i j

namespace Track

variable (T : Track m k)

theorem distanceSum_nonneg (i j : Fin n) : 0 ≤ T.distanceSum i j :=
  sum_nonneg fun u _ => sum_nonneg fun v _ =>
    mul_nonneg (mul_nonneg (T.nonneg u _) (T.nonneg v _)) (abs_nonneg _)

theorem a_le (u : Fin (k + 1)) (i : Fin n) : T.a u i ≤ m i := by
  rw [← T.total i]
  exact single_le_sum (fun v _ => T.nonneg v i) (mem_univ _)

include T in
theorem m_nonneg (i : Fin n) : 0 ≤ m i := (T.nonneg 0 i).trans (T.a_le 0 i)

include T in
theorem m_le_sum (i : Fin n) : m i ≤ ∑ j, m j :=
  single_le_sum (fun j _ => T.m_nonneg j) (mem_univ _)

/-- Total signed rise over the polygons in one track. -/
def moment : ℝ := ∑ j, T.rise j

/-- Sum of the weighted slope distances over all ordered polygon pairs. -/
def totalDistance : ℝ := ∑ i, ∑ j, T.distanceSum i j

theorem totalDistance_nonneg : 0 ≤ T.totalDistance :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => T.distanceSum_nonneg i j

theorem deviation_bound (u : Fin (k + 1)) (i : Fin n) :
    |T.a u i * ((∑ j, m j) * T.r u - T.moment)| ≤ T.totalDistance := by
  have heq : T.a u i * ((∑ j, m j) * T.r u - T.moment) =
      ∑ j, ∑ v, T.a u i * T.a v j * (T.r u - T.r v) := by
    unfold moment
    rw [sum_mul, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← T.total j, rise, sum_mul, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro v _
    ring
  rw [heq]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (single_le_sum (s := univ) (f := fun i => ∑ j, T.distanceSum i j)
    (fun i _ => sum_nonneg fun j _ => T.distanceSum_nonneg i j) (mem_univ i))
  apply sum_le_sum
  intro j _
  apply (abs_sum_le_sum_abs _ _).trans
  unfold distanceSum
  simp only [abs_mul, abs_of_nonneg (T.nonneg _ _)]
  exact single_le_sum (f := fun a => ∑ b, T.a a i * T.a b j * |T.r a - T.r b|)
    (fun a _ => sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (T.nonneg a i) (T.nonneg b j)) (abs_nonneg _)) (mem_univ u)

variable (hM : 0 < ∑ j, m j)

/-- Normalize slot widths by total width and recenter and rescale the slopes. -/
def normalized (hM : 0 < ∑ j, m j) : Track (fun i => m i / ∑ j, m j) k where
  a := fun u i => T.a u i / ∑ j, m j
  r := fun u => (∑ j, m j) * ((∑ j, m j) * T.r u - T.moment)
  nonneg := fun u i => div_nonneg (T.nonneg u i) hM.le
  total := by
    intro i
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, T.total]
  mono := fun _ _ h => mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mul_le_mul_of_nonneg_left (T.mono h) hM.le) _) hM.le

theorem normalized_product (u : Fin (k + 1)) (i : Fin n) :
    (T.normalized hM).a u i * (T.normalized hM).r u =
      T.a u i * ((∑ j, m j) * T.r u - T.moment) := by
  change T.a u i / (∑ j, m j) * ((∑ j, m j) * _) = _
  rw [← mul_assoc, div_mul_cancel₀ _ hM.ne']

theorem normalized_rise (i : Fin n) :
    (T.normalized hM).rise i = (∑ j, m j) * T.rise i - m i * T.moment := by
  unfold rise
  simp_rw [T.normalized_product]
  rw [← T.total i, mul_sum, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  ring

theorem normalized_dist (i j : Fin n) :
    (T.normalized hM).distanceSum i j = T.distanceSum i j := by
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  have hr : (T.normalized hM).r u - (T.normalized hM).r v =
      (∑ j, m j) ^ 2 * (T.r u - T.r v) := by
    unfold normalized
    dsimp
    ring
  rw [hr, abs_mul, abs_of_nonneg (sq_nonneg _)]
  simp only [normalized]
  field_simp

theorem normalized_a_le (u : Fin (k + 1)) (i : Fin n) : (T.normalized hM).a u i ≤ 1 :=
  (div_le_one hM).mpr ((T.a_le u i).trans (T.m_le_sum i))

end Track

theorem Boundary.total (P : Boundary B s t) :
    P.lo.totalDistance + P.hi.totalDistance = 4 * mass B := by
  simp only [Track.totalDistance, mass, mul_sum, P.dist, sum_add_distrib]

theorem Boundary.moment_closed (P : Boundary B s t) :
    P.lo.moment + P.hi.moment = 0 := by
  rw [Track.moment, Track.moment, ← sum_add_distrib]
  exact sum_eq_zero fun i _ => P.closed i

theorem Boundary.total_width_pos (P : Boundary B s t) (hne : B ≠ 0) : 0 < ∑ i, P.m i := by
  by_contra! h
  have hm (i : Fin n) := le_antisymm ((P.lo.m_le_sum i).trans h) (P.lo.m_nonneg i)
  have hz {l : ℕ} (T : Track P.m l) (u : Fin (l+1)) (i : Fin n) : T.a u i = 0 :=
    le_antisymm ((T.a_le u i).trans (hm i).le) (T.nonneg u i)
  apply hne
  ext i j
  simpa [Track.distanceSum, hz] using P.dist i j

/-- Boundary representation with normalized widths and adjusted lower and upper tracks. -/
def Boundary.normalize (P : Boundary B s t) (h : 0 < ∑ i, P.m i) : Boundary B s t where
  m := fun i => P.m i / ∑ j, P.m j
  lo := P.lo.normalized h
  hi := P.hi.normalized h
  closed := by
    intro i
    rw [Track.normalized_rise, Track.normalized_rise]
    linear_combination (∑ j, P.m j) * P.closed i - P.m i * P.moment_closed
  dist := by
    intro i j
    rw [Track.normalized_dist, Track.normalized_dist]
    exact P.dist i j

theorem Boundary.bounded_edges (P : Boundary B s t) (hne : B ≠ 0) :
    ∃ e : Code n (Slots s t), Balanced e ∧ edgeMatrix e = B ∧
      ∀ i u, |(e i u).1| ≤ 1 ∧ |(e i u).2| ≤ 4 * mass B := by
  let h := P.total_width_pos hne
  let Q := P.normalize h
  refine ⟨edgeFamily Q.lo Q.hi, Q.balanced, Q.edgeMatrix_eq, ?_⟩
  intro i u
  rcases u with u | u
  · change |1 * (P.lo.normalized h).a u i| ≤ 1 ∧
      |(P.lo.normalized h).a u i * (P.lo.normalized h).r u| ≤ _
    rw [one_mul, abs_of_nonneg ((P.lo.normalized h).nonneg u i), Track.normalized_product,
      ← P.total]
    exact ⟨P.lo.normalized_a_le h u i, (P.lo.deviation_bound u i).trans
      (le_add_of_nonneg_right P.hi.totalDistance_nonneg)⟩
  · change |-1 * (P.hi.normalized h).a u i| ≤ 1 ∧
      |(P.hi.normalized h).a u i * (P.hi.normalized h).r u| ≤ _
    rw [neg_one_mul, abs_neg, abs_of_nonneg ((P.hi.normalized h).nonneg u i),
      Track.normalized_product, ← P.total]
    exact ⟨P.hi.normalized_a_le h u i, (P.hi.deviation_bound u i).trans
      (le_add_of_nonneg_left P.lo.totalDistance_nonneg)⟩

end Planar

end
end Normalize

/-! # Compactification of finite edge codes -/

@[expose] public section Compact
noncomputable section
open Finset
namespace Planar

variable {n k s t : ℕ} {B : Mat n}

private theorem min_abs_zero (x y u v : ℝ) (h : min (x * u) (y * v) = 0) :
    0 = min (|x| * |v|) (|y| * |u|) := by
  apply le_antisymm
  · exact le_min (by positivity) (by positivity)
  · rcases min_choice (x*u) (y*v) with he | he
    · rcases mul_eq_zero.mp (he.symm.trans h) with rfl | rfl
      · exact (min_le_left _ _).trans (by simp)
      · exact (min_le_right _ _).trans (by simp)
    · rcases mul_eq_zero.mp (he.symm.trans h) with rfl | rfl
      · exact (min_le_right _ _).trans (by simp)
      · exact (min_le_left _ _).trans (by simp)

theorem continuous_overlap {X : Type*} [TopologicalSpace X]
    {f g : X → Point} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => overlap (f x) (g x)) := by
  have h := Continuous.if_le
    (continuous_const (y := (0 : ℝ)))
    ((hf.fst.abs.mul hg.snd.abs).min (hf.snd.abs.mul hg.fst.abs))
    ((hf.fst.mul hg.fst).min (hf.snd.mul hg.snd))
    (continuous_const (y := (0 : ℝ)))
    (fun x => min_abs_zero (f x).1 (f x).2 (g x).1 (g x).2)
  simpa only [overlap, ← lt_min_iff, ← not_lt, ite_not, Pi.mul_apply] using h

variable {ι : Type*} [Fintype ι]

theorem continuous_edgeMatrix : Continuous (edgeMatrix (ι := ι) (n := n)) := by
  apply continuous_matrix
  intro i j
  have hc (a : Fin n) (u : ι) : Continuous (fun e : Code n ι => e a u) :=
    continuous_apply_apply a u
  simp only [edgeMatrix_apply]
  apply Continuous.div_const
  apply Continuous.sub
  · exact ((continuous_finsetSum _ (fun u _ => (hc i u).fst.abs)).mul
      (continuous_finsetSum _ (fun u _ => (hc j u).snd.abs))).add
        ((continuous_finsetSum _ (fun u _ => (hc i u).snd.abs)).mul
          (continuous_finsetSum _ (fun u _ => (hc j u).fst.abs)))
  · exact continuous_const.mul (continuous_finsetSum _ fun u _ =>
      continuous_finsetSum _ fun v _ => continuous_overlap (hc i u) (hc j v))

theorem isClosed_balanced : IsClosed {e : Code n ι | Balanced e} := by
  have hc (a : Fin n) (u : ι) : Continuous (fun e : Code n ι => e a u) :=
    continuous_apply_apply a u
  simp only [Balanced, Set.ofPred_forall, Set.ofPred_and]
  apply isClosed_iInter
  intro i
  exact (isClosed_eq (continuous_finsetSum _ (fun u _ => (hc i u).fst)) continuous_const).inter
    (isClosed_eq (continuous_finsetSum _ (fun u _ => (hc i u).snd)) continuous_const)

theorem continuous_mass : Continuous (mass (n := n)) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_id.matrix_elem i j

/-- Bounded finite edge codes. No slope ordering is required at the limit.
A limiting edge is allowed to be vertical. -/
def codeBox (n : ℕ) (ι : Type*) (C : ℝ) : Set (Code n ι) :=
  Set.Icc (fun _ _ => (-1, -C)) (fun _ _ => (1, C))

/-- Mixed-area matrices of balanced codes with bounded coordinates and bounded track lengths. -/
def window (n : ℕ) (C : ℝ) : Set (Mat n) :=
  ⋃ s : Fin (N n + 1), ⋃ t : Fin (N n + 1),
    edgeMatrix '' (codeBox n (Slots s.val t.val) C ∩ {e | Balanced e})

theorem isCompact_window (n : ℕ) (C : ℝ) : IsCompact (window n C) := by
  apply isCompact_iUnion
  intro s
  apply isCompact_iUnion
  intro t
  exact (isCompact_Icc.inter_right isClosed_balanced).image continuous_edgeMatrix

private theorem zero_balanced : Balanced (0 : Code n ι) := by simp [Balanced]

private theorem zero_matrix : edgeMatrix (0 : Code n ι) = 0 := by
  ext i j
  simp [edgeMatrix_apply, overlap]

theorem Boundary.mem_window (P : Boundary B s t) {C : ℝ} (hC : 4 * mass B ≤ C) :
    B ∈ window n C := by
  by_cases h : B = 0
  · subst B
    have hC0 : 0 ≤ C := by simpa [mass] using hC
    refine Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨0, 0, ⟨?_, ?_⟩, ?_⟩⟩
    · constructor
      · intro i u
        exact ⟨by norm_num, neg_nonpos.mpr hC0⟩
      · intro i u
        exact ⟨zero_le_one, hC0⟩
    · exact zero_balanced
    · exact zero_matrix
  obtain ⟨_, _, ⟨D⟩⟩ := P.states
  obtain ⟨l, hl, ⟨D'⟩⟩ := D.compress h
  have hle : l ≤ N n := hl.trans (N_mono (by simpa using B.rank_le_card_width))
  obtain ⟨a, b, hab, ⟨Q⟩⟩ := D'.boundary
  obtain ⟨e, he, hB, he'⟩ := Q.bounded_edges h
  refine Set.mem_iUnion.mpr ⟨⟨a, by omega⟩, Set.mem_iUnion.mpr
    ⟨⟨b, by omega⟩, e, ⟨?_, he⟩, hB⟩⟩
  constructor
  · intro i u
    exact ⟨(abs_le.mp (he' i u).1).1, (abs_le.mp ((he' i u).2.trans hC)).1⟩
  · intro i u
    exact ⟨(abs_le.mp (he' i u).1).2, (abs_le.mp ((he' i u).2.trans hC)).2⟩

end Planar

end
end Compact

/-! # Regrouping an arbitrary finite polygonal representation into tracks

We order the finite union of all slopes. On the lower chain the slope is
vertical increment divided by horizontal increment. On the upper chain the
denominator is its absolute value. The equality of first variations is
preserved for all test bodies, even when slopes coincide or edges vanish.
-/

@[expose] public section Regroup
noncomputable section
open Finset MeasureTheory OAI.Paper092
open VolumePolynomials VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarCorner VolumePolynomials.PlanarEdges
open scoped Pointwise
namespace Planar

variable {n k : ℕ} {ι : Type*} [Fintype ι]

/-- Vertical increment divided by the absolute horizontal increment. -/
def slope (e : Point) := e.2 / |e.1|

theorem sorted_slopes {r : Fin n → ℕ} (e : ∀ i, Fin (r i) → Point) :
    ∃ k : ℕ, ∃ y : Fin (k+1) ↪o ℝ, ∀ i u, ∃ j, y j = slope (e i u) := by
  classical
  let f : (Σ i, Fin (r i)) → ℝ := fun p => slope (e p.1 p.2)
  let S := insert 0 (univ.image f)
  have hs : 0 < S.card := card_pos.mpr ⟨0, mem_insert_self _ _⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  refine ⟨k, S.orderEmbOfFin hk, fun i u => ?_⟩
  have hm : slope (e i u) ∈ S :=
    mem_insert_of_mem (mem_image.mpr ⟨⟨i,u⟩, mem_univ _, rfl⟩)
  exact (show slope (e i u) ∈ Set.range (S.orderEmbOfFin hk) by
    rw [range_orderEmbOfFin]; exact hm)

/-- Total horizontal width at the specified slope in the chosen orientation. -/
def grouped (y : Fin (k + 1) ↪o ℝ) (e : ι → Point) (σ : ℝ) (j : Fin (k + 1)) : ℝ :=
  ∑ u, if y j = slope (e u) then max (σ * (e u).1) 0 else 0

theorem grouped_nonneg (y : Fin (k + 1) ↪o ℝ) (e : ι → Point) (σ : ℝ) (j : Fin (k + 1)) :
    0 ≤ grouped y e σ j := by
  apply sum_nonneg
  intro u _
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem grouped_sum (y : Fin (k + 1) ↪o ℝ) (e : ι → Point) (σ : ℝ)
    (hs : ∀ u, ∃ j, y j = slope (e u)) (f : ℝ → ℝ) :
    (∑ j, grouped y e σ j * f (y j)) = ∑ u, max (σ * (e u).1) 0 * f (slope (e u)) := by
  simp only [grouped, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  obtain ⟨j, hj⟩ := hs u
  rw [Fintype.sum_eq_single j]
  · simp [hj]
  · intro a ha
    have hn : y a ≠ slope (e u) := fun he => ha (y.injective (he.trans hj.symm))
    simp [hn]

theorem grouped_total {P : PlanarBody} (y : Fin (k + 1) ↪o ℝ) {e : ι → Point}
    (he : Represents P e) (hs : ∀ u, ∃ j, y j = slope (e u)) :
    (∑ j, grouped y e 1 j) = width P ∧ (∑ j, grouped y e (-1) j) = width P := by
  have h₁ := grouped_sum y e 1 hs (fun _ => 1)
  have h₂ := grouped_sum y e (-1) hs (fun _ => 1)
  simpa only [one_mul, neg_one_mul, mul_one, he.signed_variation.1, he.signed_variation.2.2.1]
    using And.intro h₁ h₂

/-- Support value in the direction normal to the edge vector. -/
def edgeSupport (A : PlanarBody) (e : Point) :=
  SupportGeometry.support (A : Set Point) (normal e)

theorem edgeSupport_step (A : PlanarBody) (σ r : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    edgeSupport A (step σ r a) = a * edgeSupport A (σ, r) := by
  have he : step σ r a = a • ((σ, r) : Point) := by ext <;> simp [step, mul_comm]
  unfold edgeSupport
  rw [he, normal_smul, support_smul_functional _ _ ha]

theorem edgeSupport_split (A : PlanarBody) (e : Point) (he : e.1 = 0 → e = 0) :
    edgeSupport A e = max e.1 0 * edgeSupport A (1, slope e) +
      max (-e.1) 0 * edgeSupport A (-1, slope e) := by
  rcases lt_trichotomy 0 e.1 with hp | hz | hn
  · have h : e = step 1 (slope e) e.1 := by
      ext <;> simp [step, slope, abs_of_pos hp, mul_div_cancel₀ _ hp.ne']
    rw [max_eq_left hp.le, max_eq_right (neg_nonpos.mpr hp.le), zero_mul, add_zero,
      ← edgeSupport_step _ _ _ hp.le, ← h]
  · obtain rfl := he hz.symm
    simp [edgeSupport]
  · have h : e = step (-1) (slope e) (-e.1) := by
      ext <;> simp [step, slope, abs_of_neg hn, mul_div_cancel₀ _ (neg_pos.mpr hn).ne']
    rw [max_eq_right hn.le, max_eq_left (neg_nonneg.mpr hn.le), zero_mul, zero_add,
      ← edgeSupport_step _ _ _ (neg_nonneg.mpr hn.le), ← h]

theorem represented_boundary (K : Tuple n)
    (hr : ∀ i, ∃ r : ℕ, ∃ e : Fin r → Point, Represents (K i) e) :
    ∃ s t : ℕ, Nonempty (Boundary (mixedMatrix K) s t) := by
  obtain ⟨Q, hQ, r, e, he, hn⟩ := represented_no_vertical K hr
  obtain ⟨k, y, hy⟩ := sorted_slopes e
  let m (i : Fin n) := width (Q i)
  let L : Track m k := ⟨fun u i => grouped y (e i) 1 u, y,
    fun u i => grouped_nonneg _ _ _ _, fun i => (grouped_total y (he i) (hy i)).1, y.monotone⟩
  let U : Track m k := ⟨fun u i => grouped y (e i) (-1) u, y,
    fun u i => grouped_nonneg _ _ _ _, fun i => (grouped_total y (he i) (hy i)).2, y.monotone⟩
  have hrep (i : Fin n) : Represents (Q i) (edgeFamily L U i) := by
    intro A
    rw [he i, Fintype.sum_sum_type]
    change (∑ u, edgeSupport A (e i u)) =
      (∑ u, edgeSupport A (step 1 (y u) (grouped y (e i) 1 u))) +
      ∑ u, edgeSupport A (step (-1) (y u) (grouped y (e i) (-1) u))
    simp_rw [edgeSupport_step A _ _ (grouped_nonneg y (e i) _ _)]
    rw [grouped_sum y (e i) 1 (hy i) (fun r => edgeSupport A (1, r)),
      grouped_sum y (e i) (-1) (hy i) (fun r => edgeSupport A (-1, r)),
      ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    simpa only [one_mul, neg_one_mul] using edgeSupport_split A (e i u) (hn i u)
  rw [← hQ, represented_matrix hrep]
  exact ⟨k, k, ⟨boundaryOfTracks L U (fun i => (hrep i).balance)⟩⟩

theorem Balanced.boundary {e : Code n ι} (he : Balanced e) :
    ∃ s t : ℕ, Nonempty (Boundary (edgeMatrix e) s t) := by
  obtain ⟨K, hK, hM⟩ := he.realize
  rw [← hM]
  apply represented_boundary
  intro i
  refine ⟨Fintype.card ι, fun u => e i ((Fintype.equivFin ι).symm u), ?_⟩
  intro A
  exact (hK i A).trans ((Fintype.equivFin ι).symm.sum_comp
    (fun u => edgeSupport A (e i u))).symm

theorem boundary_of_window {B : Mat n} {C : ℝ} (h : B ∈ window n C) :
    ∃ s t : ℕ, Nonempty (Boundary B s t) := by
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp h
  obtain ⟨t, e, ⟨_, he⟩, rfl⟩ := Set.mem_iUnion.mp hs
  exact Balanced.boundary he

end Planar

end
end Regroup

end Papers.HeineShephard
