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

public import Papers.HeineShephard.PlanarRealization.Reflections

namespace Papers.HeineShephard

/-! # Null mixed-area rows and exact segment probes -/

@[expose] public section NullSegments
noncomputable section
open Matrix Finset MeasureTheory
open VolumePolynomials.PlanarCorner VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace Planar

open Plucker

namespace Probes

variable {A : PlanarBody} {u v : Point}

/-- The chord vectors of a body, allowing the zero chord. -/
def Chord (A : PlanarBody) (v : Point) : Prop := ∃ p ∈ A, ∃ q ∈ A, v = p-q

theorem Chord.neg (h : Chord A v) : Chord A (-v) := by
  obtain ⟨p,hp,q,hq,rfl⟩ := h
  exact ⟨q,hq,p,hp,neg_sub _ _⟩

theorem Chord.upper (h : Chord A v) (u : Point) :
    normal u v ≤ M A (segmentBody u) := by
  obtain ⟨p,hp,q,hq,rfl⟩ := h
  have hh := normal_le hq (-u)
  rw [normal_neg,neg_apply] at hh
  rw [map_sub, M_seg, sub_eq_add_neg]
  exact add_le_add (normal_le hp _) hh

theorem Chord.lower (h : Chord A v) (u : Point) :
    -M A (segmentBody u) ≤ normal u v := by
  have hh := h.neg.upper u
  rwa [map_neg, neg_le] at hh

theorem extreme_chord (A : PlanarBody) (u : Point) :
    ∃ v, Chord A v ∧ normal u v = M A (segmentBody u) := by
  obtain ⟨p,hp,h⟩ := hit A u
  obtain ⟨q,hq,h'⟩ := hit A (-u)
  unfold Hits at h h'
  rw [normal_neg,neg_apply] at h'
  exact ⟨p-q, ⟨p,hp,q,hq,rfl⟩, by rw [map_sub, M_seg, sub_eq_add_neg, h, h']⟩

theorem det_chords (ha : Polygon A) (hu : Chord A u) (hv : Chord A v) :
    |determinant u v| ≤ M A A := by
  obtain ⟨p,hp,q,hq,rfl⟩ := hu
  obtain ⟨r,hr,s,hs,rfl⟩ := hv
  rw [← M_seg_seg, M_comm]
  exact (chord_le (polygon_seg _) hr hs).trans ((M_comm _ _).trans_le (chord_le ha hp hq))

theorem chord_line (ha : Polygon A) (hz : M A A = 0) (hu : Chord A u)
    (hu' : u ≠ 0) (hv : Chord A v) : ∃ a : ℝ, v = a • u :=
  collinear hu' (abs_nonpos_iff.mp ((det_chords ha hu hv).trans_eq hz))

theorem zero_segment (ha : Polygon A) (hz : M A A = 0) :
    ∃ u, ∀ B, Polygon B → M A B = M (segmentBody u) B := by
  by_cases hpos : ∃ w, 0 < M A (segmentBody w)
  · obtain ⟨w,hw⟩ := hpos
    obtain ⟨u,hu,he⟩ := extreme_chord A w
    have hne : u ≠ 0 := fun h => by rw [h, map_zero] at he; exact hw.ne he
    obtain ⟨p,hp,q,hq,rfl⟩ := hu
    have hseg (r) (hr : r ∈ A) : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ r-q = a • (p-q) := by
      have hd : Chord A (p-q) := ⟨p,hp,q,hq,rfl⟩
      have hr' : Chord A (r-q) := ⟨r,hr,q,hq,rfl⟩
      obtain ⟨a,heq⟩ := chord_line ha hz hd hne hr'
      have hle := hr'.upper w
      have hge := Chord.upper (A := A) (v := p-r) ⟨p,hp,r,hr,rfl⟩ w
      rw [heq, map_smul, smul_eq_mul, he] at hle
      rw [show p-r = p-q-(r-q) by abel, heq, map_sub, map_smul, smul_eq_mul, he] at hge
      exact ⟨a, nonneg_of_mul_nonneg_left (by linarith only [hge]) hw,
        le_of_mul_le_mul_right (by simpa only [one_mul] using hle) hw, heq⟩
    refine ⟨p-q, fun B hb => ?_⟩
    obtain ⟨_,e,hB⟩ := hb
    symm
    apply chord_eq hB hp hq
    intro i
    rcases le_total 0 (normal (e i) (p-q)) with h | h
    · left
      apply (hits_iff hp).mpr
      intro r hr
      obtain ⟨a,_,ha',he'⟩ := hseg r hr
      have hh := mul_le_mul_of_nonneg_right ha' h
      rw [one_mul, ← smul_eq_mul, ← map_smul, ← he', map_sub, map_sub] at hh
      linarith only [hh]
    · right
      apply (hits_iff hq).mpr
      intro r hr
      obtain ⟨a,ha',_,he'⟩ := hseg r hr
      have hh := mul_nonpos_of_nonneg_of_nonpos ha' h
      rwa [← smul_eq_mul, ← map_smul, ← he', map_sub, sub_nonpos] at hh
  · obtain ⟨p,hp⟩ := A.nonempty
    refine ⟨p-p, fun B hb => ?_⟩
    obtain ⟨_,e,hB⟩ := hb
    symm
    apply chord_eq hB hp hp
    intro i
    left
    apply (hits_iff hp).mpr
    intro r hr
    have hh := (Chord.upper (A := A) (v := r-p) ⟨r,hr,p,hp,rfl⟩ (e i)).trans
      (not_lt.mp fun h => hpos ⟨e i,h⟩)
    rwa [map_sub, sub_nonpos] at hh

theorem segment_scale (ha : Polygon A) (u : Point) (a : ℝ) :
    M A (segmentBody (a • u)) = |a| * M A (segmentBody u) := by
  obtain ⟨_,_,h⟩ := ha
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [← M_rep_seg h, mul_left_comm, ← M_rep_seg h, mul_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, abs_mul]

end Probes
end Planar

end
end NullSegments

/-! # Heine's bounds with three segment probes

The lower bound is proved by selecting three chords attaining the three
widths. One of the three pairs of chords must realize at least the minimum
in Heine's formula. This avoids assumptions on the positions and relative
intersections of the six supporting lines.
-/

@[expose] public section ProbeBounds
noncomputable section
open Matrix Finset MeasureTheory
open VolumePolynomials.PlanarCorner VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace Planar

/-- Product of the three off-diagonal entries joining the first three probes. -/
def D (B : Mat 4) := B 0 1 * B 0 2 * B 1 2

/-- Symmetric quadratic expression in the three opposite-entry products. -/
def Q (B : Mat 4) :=
  2 * (X B * Y B + Y B * Z B + Z B * X B) - X B ^ 2 - Y B ^ 2 - Z B ^ 2

/-- The first three diagonal entries of the mixed-area matrix vanish. -/
def ThreeProbes (B : Mat 4) : Prop := B 0 0 = 0 ∧ B 1 1 = 0 ∧ B 2 2 = 0

/-- Lower and upper bounds on the fourth diagonal entry after scaling by the probe product. -/
def ProbeBounds (B : Mat 4) : Prop :=
  min (Q B / 4) (min (X B * (Y B + Z B - X B))
    (min (Y B * (X B + Z B - Y B)) (Z B * (X B + Y B - Z B)))) ≤ D B * B 3 3 ∧
    D B * B 3 3 ≤ Q B / 2

namespace Probes
open Plucker

variable {p q r a b c : ℝ} {B : Mat 4}

/-- Sum of the three pairwise products of p, q and r. -/
def S (p q r : ℝ) := p*q + q*r + r*p

/-- Minimum of the four candidate lower bounds for the three-probe formula. -/
def lower (p q r : ℝ) :=
  min (S p q r) (min (2*p * (q+r)) (min (2*q*(p+r)) (2*r*(p+q))))

theorem split (h : Triangle B) :
    ∃ p q r : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ X B = q+r ∧ Y B = p+r ∧ Z B = p+q := by
  obtain ⟨hx,hy,hz⟩ := h
  refine ⟨(Y B + Z B - X B)/2, (X B + Z B - Y B)/2, (X B + Y B - Z B)/2, ?_⟩
  exact ⟨by linarith, by linarith, by linarith, by ring, by ring, by ring⟩

theorem bounds_iff (hx : X B = q + r) (hy : Y B = p + r) (hz : Z B = p + q) :
    ProbeBounds B ↔ lower p q r ≤ D B * B 3 3 ∧ D B * B 3 3 ≤ 2*S p q r := by
  have hQ : Q B = 4*S p q r := by unfold Q S; rw [hx,hy,hz]; ring
  unfold ProbeBounds lower
  rw [hQ, hx, hy, hz, show 4*S p q r / 4 = S p q r by ring,
    show 4*S p q r / 2 = 2*S p q r by ring,
    show (q+r)*(p+r+(p+q)-(q+r)) = 2*p * (q+r) by ring,
    show (p+r)*(q+r+(p+q)-(p+r)) = 2*q*(p+r) by ring,
    show (p+q)*(q+r+(p+r)-(p+q)) = 2*r*(p+q) by ring]

theorem pair_estimate (hr : 0 ≤ r) (ha : a ≤ p) (hb : b ≤ q) (hab : 0 ≤ a + b) :
    min (S p q r) (2*r*(p+q)) ≤ S p q r + r*(a+b)-a * b := by
  rcases le_or_gt (a * b) 0 with hz | hz
  · apply (min_le_left _ _).trans
    linarith only [mul_nonneg hr hab,hz]
  have h0 : 0 < a ∧ 0 < b := by
    rcases mul_pos_iff.mp hz with h | h
    · exact h
    · linarith [h.1,h.2]
  rcases le_total a r with h | h
  · apply (min_le_left _ _).trans
    linarith only [mul_nonneg hr h0.1.le,mul_le_mul_of_nonneg_right h h0.2.le]
  rcases le_total b r with h' | h'
  · apply (min_le_left _ _).trans
    linarith only [mul_nonneg hr h0.2.le,mul_le_mul_of_nonneg_left h' h0.1.le]
  apply (min_le_right _ _).trans
  unfold S
  nlinarith only [mul_le_mul (sub_le_sub_right ha r) (sub_le_sub_right hb r)
    (sub_nonneg.mpr h') (sub_nonneg.mpr (h.trans ha))]

theorem chord_estimate (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (ha : -p ≤ a ∧ a ≤ p) (hb : -q ≤ b ∧ b ≤ q) (hc : -r ≤ c ∧ c ≤ r)
    {w : ℝ} (hab : S p q r + r * (a + b) - a * b ≤ w)
    (hac : S p q r + q * (-a - c) - a * c ≤ w) (hcb : S p q r + p * (c - b) + b * c ≤ w) :
    lower p q r ≤ w := by
  rcases le_or_gt 0 (a+b) with h | h
  · have hh := (pair_estimate hr ha.2 hb.2 h).trans hab
    exact le_trans (min_le_min_left _ ((min_le_right _ _).trans (min_le_right _ _))) hh
  rcases le_or_gt 0 (-a-c) with h' | h'
  · have he := pair_estimate hq (neg_le.mp ha.1) (neg_le.mp hc.1)
      (show 0 ≤ -a + -c by linarith)
    rw [show S p r q = S p q r by unfold S; ring] at he
    apply le_trans (min_le_min_left _ ((min_le_right _ _).trans (min_le_left _ _)))
    exact he.trans (by linarith only [hac])
  · have he := pair_estimate hp (neg_le.mp hb.1) hc.2 (show 0 ≤ -b+c by linarith)
    rw [show S q r p = S p q r by unfold S; ring] at he
    apply le_trans (min_le_min_left _ (min_le_left _ _))
    exact he.trans (by linarith only [hcb])

end Probes
end Planar

end
end ProbeBounds

/-! # Three canonical widths of a triangle -/

@[expose] public section ProbeTriangle
noncomputable section
open Finset MeasureTheory OAI.Paper092
open VolumePolynomials VolumePolynomials.PlanarMixedForm VolumePolynomials.PlanarCorner
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace Planar.Probes
open Plucker

/-- Probe segment in the positive vertical direction. -/
def U := PlanarCorner.segmentBody (0,1)
/-- Probe segment in the negative horizontal direction. -/
def V := PlanarCorner.segmentBody (-1,0)
/-- Diagonal probe segment in direction (−1,1). -/
def W := PlanarCorner.segmentBody (-1,1)

/-- Widths in the coordinates X, Y, X+Y, and doubled area. -/
def Witness (x y z a : ℝ) : Prop :=
  ∃ A : PlanarBody, M A U = x ∧ M A V = y ∧ M A W = z ∧ M A A = a

theorem right_one : rightTriangle 1 1 = unitTriangle := by
  apply ConvexBody.ext
  rw [rightTriangle, coe_mapBody]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · intro hx
    exact ⟨x,hx,by simp⟩

theorem unit_doubled_area : M unitTriangle unitTriangle = 1 := by
  rw [M, unitTriangle_mixedArea]
  have hr (l : Point →L[ℝ] ℝ) :
      SupportGeometry.support (unitTriangle : Set Point) l =
        max 0 (max (l (1,0)) (l (0,1))) := by
    rw [← right_one, rightTriangle_support, one_mul, one_mul]
  norm_num [hr, normal_apply]

theorem tri_sup (a b u : Point) :
    edgeSupport (mapBody (frame a b) unitTriangle) u =
      max 0 (max (normal u a) (normal u b)) := by
  rw [edgeSupport, support_mapBody, ← right_one, rightTriangle_support]
  simp [frame_apply]

/-- Range of the three values zero, u and v. -/
def osc (u v : ℝ) := max 0 (max u v) + max 0 (max (-u) (-v))

theorem tri_probe (a b u : Point) :
    M (mapBody (frame a b) unitTriangle) (segmentBody u) = osc (normal u a) (normal u b) := by
  rw [M_seg, tri_sup, tri_sup, normal_neg, neg_apply, neg_apply]
  rfl

theorem tri_area (a b : Point) :
    M (mapBody (frame a b) unitTriangle) (mapBody (frame a b) unitTriangle) =
      |determinant a b| := by
  rw [M, mixedArea_mapBody, frame_det, mul_left_comm,
    show 2 * mixedArea volume unitTriangle unitTriangle = 1 from unit_doubled_area, mul_one]

theorem triangle (a b : Point) :
    Witness (osc a.1 b.1) (osc a.2 b.2) (osc (a.1+a.2) (b.1+b.2)) |determinant a b| := by
  refine ⟨mapBody (frame a b) unitTriangle, ?_, ?_, ?_, tri_area _ _⟩
  all_goals simp [U,V,W,tri_probe,normal_apply,sub_eq_add_neg,add_comm]

theorem osc_swap (u v : ℝ) : osc u v = osc v u := by unfold osc; rw [max_comm u v,max_comm (-u)]

theorem osc_neg (u v : ℝ) : osc (-u) (-v) = osc u v := by simp [osc,add_comm]

theorem osc_order {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) : osc u v = v := by
  rw [osc, max_eq_right hv, max_eq_right (hu.trans hv), max_eq_left (neg_le_neg hv),
    max_eq_left (neg_nonpos.mpr hu), add_zero]

theorem osc_span {u v : ℝ} (hu : u ≤ 0) (hv : 0 ≤ v) : osc u v = v-u := by
  rw [osc, max_eq_right (hu.trans hv), max_eq_right hv, max_eq_left (neg_le_neg (hu.trans hv)),
    max_eq_right (neg_nonneg.mpr hu), sub_eq_add_neg]

variable {p q r : ℝ}

theorem triangle_center (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    Witness (q+r) (p+r) (p+q) (S p q r) := by
  have h := triangle (q+r,-r) (q,p)
  dsimp only at h
  rw [osc_swap, osc_order hq (le_add_of_nonneg_right hr), osc_span (neg_nonpos.mpr hr) hp,
    sub_neg_eq_add, show q+r + -r = q by ring, add_comm q p,
      osc_order hq (le_add_of_nonneg_left hp),
    show determinant (q+r,-r) (q,p) = S p q r by unfold determinant S; ring,
    abs_of_nonneg (by unfold S; positivity)] at h
  exact h

theorem triangle_x {x y z : ℝ} (hy : 0 ≤ y)
    (hxy : y ≤ x) (hxz : z ≤ x) (ht : x ≤ y + z) : Witness x y z (x*(y+z-x)) := by
  have h := triangle (x,-y) (x,z-x)
  dsimp only at h
  rw [osc_order (hy.trans hxy) le_rfl, show z-x = -(x-z) by ring, osc_neg,
    osc_swap y (x-z), osc_order (sub_nonneg.mpr hxz) (by linarith : x-z ≤ y),
    show x + -y = x-y by ring, show x + -(x-z) = z by ring,
    osc_order (sub_nonneg.mpr hxy) (by linarith : x-y ≤ z),
    show determinant (x,-y) (x,-(x-z)) = x*(y+z-x) by unfold determinant; ring,
    abs_of_nonneg (mul_nonneg (hy.trans hxy) (sub_nonneg.mpr ht))] at h
  exact h

theorem triangle_y {x y z : ℝ} (hx : 0 ≤ x)
    (hyx : x ≤ y) (hyz : z ≤ y) (ht : y ≤ x + z) : Witness x y z (y*(x+z-y)) := by
  have h := triangle (-x,y) (z-y,y)
  dsimp only at h
  rw [osc_order (hx.trans hyx) le_rfl, show z-y = -(y-z) by ring, osc_neg,
    osc_swap x (y-z), osc_order (sub_nonneg.mpr hyz) (by linarith : y-z ≤ x),
    show -x+y = y-x by ring, show -(y-z)+y = z by ring,
    osc_order (sub_nonneg.mpr hyx) (by linarith : y-x ≤ z),
    show determinant (-x,y) (-(y-z),y) = -(y*(x+z-y)) by unfold determinant; ring, abs_neg,
    abs_of_nonneg (mul_nonneg (hx.trans hyx) (sub_nonneg.mpr ht))] at h
  exact h

theorem triangle_z {x y z : ℝ} (hx : 0 ≤ x)
    (hzx : x ≤ z) (hzy : y ≤ z) (ht : z ≤ x + y) : Witness x y z (z*(x+y-z)) := by
  have h := triangle (x,z-x) (z-y,y)
  dsimp only at h
  rw [osc_swap x (z-y), osc_order (sub_nonneg.mpr hzy) (by linarith : z-y ≤ x),
    osc_order (sub_nonneg.mpr hzx) (by linarith : z-x ≤ y),
    show x+(z-x) = z by ring, show z-y+y = z by ring, osc_order (hx.trans hzx) le_rfl,
    show determinant (x,z-x) (z-y,y) = z*(x+y-z) by unfold determinant; ring,
    abs_of_nonneg (mul_nonneg (hx.trans hzx) (sub_nonneg.mpr ht))] at h
  exact h

end Planar.Probes

end
end ProbeTriangle

/-! # Interpolation between hexagons and minimizing triangles -/

@[expose] public section ProbeWitness
noncomputable section
open Finset MeasureTheory
open VolumePolynomials.PlanarMixedForm VolumePolynomials.PlanarCorner
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace Planar.Probes
open Plucker

variable {x y z a b c p q r : ℝ}

theorem M_add (A B C : PlanarBody) : M (A+B) C = M A C + M B C := by
  rw [M,M,M,mixedArea_add_left,mul_add]

theorem M_scale (A B : PlanarBody) {t : ℝ} (ht : 0 ≤ t) : M (t • A) B = t*M A B := by
  rw [M,M,mixedArea_smul_left _ _ _ ht,mul_left_comm]

theorem M_UU : M U U = 0 := by norm_num [U,M_seg_seg,determinant]
theorem M_UV : M U V = 1 := by norm_num [U,V,M_seg_seg,determinant]
theorem M_UW : M U W = 1 := by norm_num [U,W,M_seg_seg,determinant]
theorem M_VU : M V U = 1 := (M_comm _ _).trans M_UV
theorem M_VV : M V V = 0 := by norm_num [V,M_seg_seg,determinant]
theorem M_VW : M V W = 1 := by norm_num [V,W,M_seg_seg,determinant]
theorem M_WU : M W U = 1 := (M_comm _ _).trans M_UW
theorem M_WV : M W V = 1 := (M_comm _ _).trans M_VW
theorem M_WW : M W W = 0 := by norm_num [W,M_seg_seg,determinant]

theorem hexagon (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    Witness (q+r) (p+r) (p+q) (2*S p q r) := by
  let A := p • U + q • V + r • W
  have h (B) : M A B = p*M U B + q*M V B + r*M W B := by
    unfold A
    rw [M_add, M_add, M_scale _ _ hp, M_scale _ _ hq, M_scale _ _ hr]
  have hu : M A U = q+r := by rw [h, M_UU, M_VU, M_WU]; ring
  have hv : M A V = p+r := by rw [h, M_UV, M_VV, M_WV]; ring
  have hw : M A W = p+q := by rw [h, M_UW, M_VW, M_WW]; ring
  refine ⟨A,hu,hv,hw,?_⟩
  rw [h, M_comm U, M_comm V, M_comm W, hu, hv, hw, S]
  ring

theorem Witness.interpolate (ha : Witness x y z a) (hb : Witness x y z b)
    (hc : a ≤ c) (hc' : c ≤ b) : Witness x y z c := by
  obtain ⟨A,hU,hV,hW,hA⟩ := ha
  obtain ⟨B,hU',hV',hW',hB⟩ := hb
  let f (t : ℝ) := (1-t)*((1-t)*a + t*M A B) + t*((1-t)*M A B + t*b)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨t,ht,hc⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn
    (show c ∈ Set.Icc _ _ by simpa [f] using And.intro hc hc')
  let C := (1-t) • A + t • B
  have h (K) : M C K = (1-t)*M A K + t*M B K := by
    unfold C
    rw [M_add, M_scale _ _ (sub_nonneg.mpr ht.2), M_scale _ _ ht.1]
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rw [h,hU,hU']; ring
  · rw [h,hV,hV']; ring
  · rw [h,hW,hW']; ring
  · rw [h,M_comm A,M_comm B,h,h,hA,hB,M_comm B A]
    exact hc

theorem dominant (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : 2 * p * (q + r) < S p q r) : p < q ∧ p < r := by
  unfold S at h
  constructor
  · by_contra! h'
    linarith only [h,mul_le_mul_of_nonneg_right h' hr,mul_nonneg hp hq]
  · by_contra! h'
    linarith only [h,mul_le_mul_of_nonneg_right h' hq,mul_nonneg hp hr]

theorem attainable (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hl : lower p q r ≤ a) (hu : a ≤ 2 * S p q r) : Witness (q+r) (p+r) (p+q) a := by
  have h := hexagon hp hq hr
  rcases le_or_gt (S p q r) a with he | he
  · exact (triangle_center hp hq hr).interpolate h he hu
  have h' := (min_le_iff.mp hl).resolve_left he.not_ge
  rcases min_le_iff.mp h' with hx | hyz
  · obtain ⟨h₁,h₂⟩ := dominant hp hq hr (hx.trans_lt he)
    apply (triangle_x (x := q+r) (z := p+q) (add_nonneg hp hr)
      (by linarith) (by linarith) (by linarith)).interpolate h _ hu
    linarith only [hx]
  rcases min_le_iff.mp hyz with hy | hz
  · obtain ⟨h₁,h₂⟩ := dominant hq hp hr (by
      rw [show S q p r = S p q r by unfold S; ring]
      exact hy.trans_lt he)
    apply (triangle_y (y := p+r) (z := p+q) (add_nonneg hq hr)
      (by linarith) (by linarith) (by linarith)).interpolate h _ hu
    linarith only [hy]
  · obtain ⟨h₁,h₂⟩ := dominant hr hp hq (by
      rw [show S r p q = S p q r by unfold S; ring]
      exact hz.trans_lt he)
    apply (triangle_z (y := p+r) (z := p+q) (add_nonneg hq hr)
      (by linarith) (by linarith) (by linarith)).interpolate h _ hu
    linarith only [hz]

end Planar.Probes

end
end ProbeWitness

/-! # A chord proof of the three-width lower bound -/

@[expose] public section ProbeChords
noncomputable section
open Matrix Finset MeasureTheory
open VolumePolynomials.PlanarCorner VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace Planar.Probes
open Plucker

variable {A : PlanarBody} {u v a b : Point} {p q r : ℝ}

theorem normal_sum (u v a : Point) : normal (u+v) a = normal u a + normal v a := by
  simp only [normal_apply, Prod.fst_add, Prod.snd_add]
  ring

theorem det_projected (ha : Polygon A) (u v : Point) (ha' : Chord A a) (hb' : Chord A b) :
    normal u a * normal v b - normal v a * normal u b ≤ |determinant u v| * M A A := by
  have he : normal u a * normal v b - normal v a * normal u b =
      determinant u v * determinant a b := by
    simp only [normal_apply, determinant]
    ring
  rw [he]
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (det_chords ha ha' hb') (abs_nonneg _)))

theorem three_chords (h : Polygon A) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hu : M A (segmentBody u) = q + r) (hv : M A (segmentBody v) = p + r)
    (hw : M A (segmentBody (u + v)) = p + q) :
    lower p q r ≤ |determinant u v| * M A A := by
  obtain ⟨a,ha,ha'⟩ := extreme_chord A u
  obtain ⟨b,hb,hb'⟩ := extreme_chord A v
  obtain ⟨c,hc,hc'⟩ := extreme_chord A (u+v)
  rw [hu] at ha'
  rw [hv] at hb'
  rw [hw, normal_sum] at hc'
  have hca : normal v c = p+q-normal u c := by linarith only [hc']
  have hua := ha.upper (u+v)
  have hub := hb.upper (u+v)
  rw [hw, normal_sum, ha'] at hua
  rw [hw, normal_sum, hb'] at hub
  have hlo (d) (hd : Chord A d) : -(q+r) ≤ normal u d ∧ -(p+r) ≤ normal v d :=
    ⟨by rw [← hu]; exact hd.lower _, by rw [← hv]; exact hd.lower _⟩
  refine chord_estimate (a := normal v a + r) (b := normal u b + r)
    (c := normal u c - q) hp hq hr ?_ ?_ ?_ ?_ ?_ ?_
  · constructor <;> linarith only [hua,(hlo a ha).2]
  · constructor <;> linarith only [hub,(hlo b hb).1]
  · have huc := hc.upper u
    have hvc := hc.upper v
    rw [hu] at huc
    rw [hv] at hvc
    constructor <;> linarith only [huc,hvc,hc']
  · have hh := det_projected h u v ha hb
    rw [ha',hb'] at hh
    unfold S
    linarith only [hh]
  · have hh := det_projected h u v ha hc
    rw [ha',hca] at hh
    unfold S
    linarith only [hh]
  · have hh := det_projected h u v hc hb
    rw [hb',hca] at hh
    unfold S
    linarith only [hh]

variable {B : Mat 4}

theorem probe_det (hb : B.IsSymm) (h : ThreeProbes B) :
    B.det = 2 * D B * B 3 3 - Q B := by
  obtain ⟨h0,h1,h2⟩ := h
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    show (1 : Fin 4).succAbove 2 = 3 from rfl, show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl, h0,h1,h2, symm_entry hb 1 0, symm_entry hb 2 0,
      symm_entry hb 2 1,
    symm_entry hb 3 0, symm_entry hb 3 1, symm_entry hb 3 2, D, Q, X, Y, Z]
  ring

end Planar.Probes

end
end ProbeChords

/-! # Necessity of Heine's inequalities for three probes -/

@[expose] public section ProbeNecessity
noncomputable section
open Finset MeasureTheory
open VolumePolynomials.PlanarCorner VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace Planar

open Plucker
namespace Probes

variable {A : PlanarBody} {B : Mat 4} {a b c : Point}

theorem D_pos (hn : Nonnegative B) (h : 0 < D B) :
    0 < B 0 1 ∧ 0 < B 0 2 ∧ 0 < B 1 2 := by
  have hh := pos_of_mul_pos_left h (hn 1 2)
  exact ⟨pos_of_mul_pos_left hh (hn _ _), pos_of_mul_pos_right hh (hn _ _),
    pos_of_mul_pos_right h (mul_nonneg (hn _ _) (hn _ _))⟩

theorem normalize (ha : Polygon A) (hn : Nonnegative B) (hd : 0 < D B)
    (hab : |determinant a b| = 2 * B 0 1) (hac : |determinant a c| = 2 * B 0 2)
    (hbc : |determinant b c| = 2 * B 1 2) (h0 : M A (segmentBody a) = 2 * B 0 3)
    (h1 : M A (segmentBody b) = 2 * B 1 3) (h2 : M A (segmentBody c) = 2 * B 2 3) :
    ∃ u v : Point, |determinant u v| = D B / 2 ∧ M A (segmentBody u) = X B ∧
      M A (segmentBody v) = Y B ∧ M A (segmentBody (u+v)) = Z B := by
  obtain ⟨h01,h02,h12⟩ := D_pos hn hd
  have h12' : 0 < 2 * B 1 2 := by positivity
  have hbc' := abs_pos.mp (hbc.trans_gt h12')
  obtain ⟨s,t,h⟩ := coordinates (det_swap_ne hbc') ((B 1 2 / 2) • a)
  have hs : |s| = B 0 1 / 2 := by
    have he := congrArg (fun x => |determinant b x|) h
    rw [det_smul, add_comm, det_combo, abs_mul, abs_mul, hbc,
      det_swap a b, abs_neg, hab, abs_of_nonneg (by positivity : 0 ≤ B 1 2 / 2)] at he
    apply mul_right_cancel₀ h12'.ne'
    linarith only [he]
  have ht : |t| = B 0 2 / 2 := by
    have he := congrArg (fun x => |determinant c x|) h
    rw [det_smul, det_combo, abs_mul, abs_mul, det_swap b c, abs_neg, hbc,
      det_swap a c, abs_neg, hac, abs_of_nonneg (by positivity : 0 ≤ B 1 2 / 2)] at he
    apply mul_right_cancel₀ h12'.ne'
    linarith only [he]
  refine ⟨s • c, t • b, ?_, ?_, ?_, ?_⟩
  · rw [det_smul, det_swap b, det_smul, abs_mul, abs_neg, abs_mul, hs, ht, hbc, D]
    ring
  · rw [segment_scale ha, hs, h2, X]
    ring
  · rw [segment_scale ha, ht, h1, Y]
    ring
  · rw [← h, segment_scale ha, abs_of_nonneg (by positivity : 0 ≤ B 1 2 / 2), h0, Z]
    ring

theorem normalized_tuple (h : Realized B) (hn : Nonnegative B) (hd : 0 < D B)
    (hz : ThreeProbes B) :
    ∃ A : PlanarBody, Polygon A ∧ M A A = 2*B 3 3 ∧
    ∃ u v : Point, |determinant u v| = D B / 2 ∧ M A (segmentBody u) = X B ∧
      M A (segmentBody v) = Y B ∧ M A (segmentBody (u+v)) = Z B := by
  obtain ⟨_,_,_,⟨P⟩⟩ := ((mixedMatrix_iff_orderedGram (B := B) (by decide)).mp h).boundary
  obtain ⟨K,hK,rfl⟩ := P.realize
  have hp (i) := Polygon.of_rep (hK i)
  obtain ⟨h0,h1,h2⟩ := hz
  obtain ⟨a,ha⟩ := zero_segment (hp 0) (show 2*mixedMatrix K 0 0 = 0 by rw [h0,mul_zero])
  obtain ⟨b,hb⟩ := zero_segment (hp 1) (show 2*mixedMatrix K 1 1 = 0 by rw [h1,mul_zero])
  obtain ⟨c,hc⟩ := zero_segment (hp 2) (show 2*mixedMatrix K 2 2 = 0 by rw [h2,mul_zero])
  refine ⟨K 3,hp 3,rfl,normalize (a := a) (b := b) (c := c) (hp 3) hn hd ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [← M_seg_seg, ← ha _ (polygon_seg _), M_comm, ← hb _ (hp 0), M_comm]
    rfl
  · rw [← M_seg_seg, ← ha _ (polygon_seg _), M_comm, ← hc _ (hp 0), M_comm]
    rfl
  · rw [← M_seg_seg, ← hb _ (polygon_seg _), M_comm, ← hc _ (hp 1), M_comm]
    rfl
  · rw [M_comm, ← ha _ (hp 3)]; rfl
  · rw [M_comm, ← hb _ (hp 3)]; rfl
  · rw [M_comm, ← hc _ (hp 3)]; rfl

end Probes

theorem Realized.probe_bounds {B : Mat 4} (h : Realized B) (hn : Nonnegative B)
    (hd : 0 < D B) (hz : ThreeProbes B) : ProbeBounds B := by
  obtain ⟨p,q,r,hp,hq,hr,hx,hy,hw⟩ := Probes.split h.triangle
  obtain ⟨A,ha,hm,u,v,huv,hu,hv,hs⟩ := Probes.normalized_tuple h hn hd hz
  rw [Probes.bounds_iff hx hy hw]
  constructor
  · have hh := Probes.three_chords ha hp hq hr (hu.trans hx) (hv.trans hy) (hs.trans hw)
    rw [huv,hm] at hh
    linarith only [hh]
  · have hh := (h.isMixed.one_positive h.symm (by decide)).det4 hn
    rw [Probes.probe_det h.symm hz] at hh
    have hQ : Q B = 4*Probes.S p q r := by unfold Q Probes.S; rw [hx,hy,hw]; ring
    linarith only [hh,hQ]

end Planar

end
end ProbeNecessity

/-! # Heine's three-segment criterion with three nonparallel probes -/

@[expose] public section ThreeSegments
noncomputable section
open Finset MeasureTheory
open VolumePolynomials VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace Planar
open Plucker

namespace Probes

theorem realize_scaled {n : ℕ} {B : Mat n} (K : Tuple n) (w : Vec n) (t : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : 0 ≤ t)
    (h : ∀ i j, B i j = t * w i * w j * M (K i) (K j)) : Realized B := by
  let L := frame (2*t,0) (0,1)
  have hl : |LinearMap.det L.toLinearMap| = 2*t := by
    unfold L
    rw [frame_det]
    simp [determinant, abs_of_nonneg ht]
  refine ⟨fun i => mapBody L (w i • K i), ?_⟩
  ext i j
  rw [mixedMatrix_apply, h, mixedArea_mapBody, hl, mixedArea_smul_left _ _ _ (hw i),
    mixedArea_smul_right _ _ _ (hw j), M]
  ring

variable {B : Mat 4}

theorem realize (hb : B.IsSymm) (hn : Nonnegative B) (hd : 0 < D B)
    (hz : ThreeProbes B) (h : Witness (X B) (Y B) (Z B) (D B * B 3 3)) : Realized B := by
  obtain ⟨A,ha,hb',hc,he⟩ := h
  obtain ⟨h0,h1,h2⟩ := hz
  obtain ⟨hp,hq,hr⟩ := D_pos hn hd
  have ha' := (M_comm U A).trans ha
  have hb'' := (M_comm V A).trans hb'
  have hc' := (M_comm W A).trans hc
  apply realize_scaled ![W,V,U,A] ![(B 1 2)⁻¹,(B 0 2)⁻¹,(B 0 1)⁻¹,(D B)⁻¹] (D B) _ hd.le
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M_UU,M_UV,M_UW,M_VU,M_VV,M_VW,M_WU,M_WV,M_WW,ha,hb',hc,he,ha',hb'',hc',
        h0,h1,h2,symm_entry hb 1 0,symm_entry hb 2 0,symm_entry hb 2 1,
        symm_entry hb 3 0,symm_entry hb 3 1,symm_entry hb 3 2, X,Y,Z,D] <;> field_simp
  · intro i
    fin_cases i <;> apply inv_nonneg.mpr <;> positivity

end Probes

variable {B : Mat 4}

theorem probe_realize (hb : B.IsSymm) (hn : Nonnegative B) (hz : ThreeProbes B)
    (hd : 0 < D B) (ht : Triangle B) (h : ProbeBounds B) : Realized B := by
  obtain ⟨p,q,r,hp,hq,hr,hx,hy,hw⟩ := Probes.split ht
  obtain ⟨hl,hu⟩ := (Probes.bounds_iff hx hy hw).mp h
  apply Probes.realize hb hn hd hz
  rw [hx,hy,hw]
  exact Probes.attainable hp hq hr hl hu

/-- Heine's three-segment criterion, §3.3. -/
theorem three_segments (hb : B.IsSymm) (hn : Nonnegative B) (hz : ThreeProbes B)
    (hd : 0 < D B) : IsMixedArea B ↔ Triangle B ∧ ProbeBounds B := by
  rw [isMixedArea_iff_matrix hb]
  change Realized B ↔ _
  exact ⟨fun h => ⟨h.triangle,h.probe_bounds hn hd hz⟩,
    fun h => probe_realize hb hn hz hd h.1 h.2⟩

end Planar

end
end ThreeSegments

/-! # Degenerate cases of the three-segment criterion -/

@[expose] public section DegenerateProbes
noncomputable section
open Matrix Finset
namespace Planar

variable {B : Mat 4}

/-- All three pairwise mixed areas vanish. The fourth column is unrestricted
apart from entrywise nonnegativity. -/
theorem parallel_probes (hb : B.IsSymm) (hn : Nonnegative B) (hz : ThreeProbes B)
    (h01 : B 0 1 = 0) (h02 : B 0 2 = 0) (h12 : B 1 2 = 0) : Realized B := by
  obtain ⟨h0,h1,h2⟩ := hz
  apply Realized.product ![B 0 3,B 1 3,B 2 3,B 3 3 / 2] ![0,0,0,1]
  · intro i
    fin_cases i
    · exact hn _ _
    · exact hn _ _
    · exact hn _ _
    · exact div_nonneg (hn _ _) (by norm_num)
  · intro i
    fin_cases i <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [symm_entry hb 1 0,symm_entry hb 2 0,symm_entry hb 2 1,
        symm_entry hb 3 0,symm_entry hb 3 1,symm_entry hb 3 2,h0,h1,h2,h01,h02,h12]

theorem Triangle.eq_xy (ht : Triangle B) (h12 : B 1 2 = 0) :
    B 0 1 * B 2 3 = B 0 2 * B 1 3 := by
  obtain ⟨hx,hy,_⟩ := ht
  simp only [X,Y,Z,h12,mul_zero,add_zero] at hx hy
  exact le_antisymm hx hy

theorem two_probes_realize (hb : B.IsSymm) (hn : Nonnegative B) (hz : ThreeProbes B)
    (hp : 0 < B 0 1) (h12 : B 1 2 = 0) (he : B 0 1 * B 2 3 = B 0 2 * B 1 3)
    (ha : B 0 1 * B 3 3 ≤ 2 * B 0 3 * B 1 3) : Realized B := by
  obtain ⟨h0,h1,h2⟩ := hz
  let φ : Fin 3 → Fin 4 := ![0,1,3]
  let C := B.submatrix φ φ
  have hC : C.IsSymm := symm_reindex hb _
  have hminor (i j : Fin 3) (hij : i < j) : C i i * C j j ≤ C i j ^ 2 := by
    have h : C i i = 0 := by
      fin_cases i
      · exact h0
      · exact h1
      · change (2 : Fin 3) < j at hij
        omega
    rw [h,zero_mul]
    exact sq_nonneg _
  have hd : 0 ≤ C.det := by
    rw [det_fin_three]
    norm_num [C,φ,h0,h1,symm_entry hb 1 0,symm_entry hb 3 0,symm_entry hb 3 1]
    linarith only [mul_le_mul_of_nonneg_left ha hp.le]
  have hr : Realized C := (isMixedArea_iff_matrix hC).mp
    ((heine_three hC (hn.reindex φ)).mpr ⟨hminor,hd⟩)
  let f : Fin 4 → Fin 3 := ![0,1,1,2]
  let s : Vec 4 := ![1,1,B 0 2 / B 0 1,1]
  have hs (i) : 0 ≤ s i := by
    fin_cases i
    · exact zero_le_one
    · exact zero_le_one
    · exact div_nonneg (hn _ _) hp.le
    · exact zero_le_one
  apply hr.of_gram (fun i => s i • unitVec (f i))
  · exact fun i j => mul_nonneg (hs i) (unitVec_nonneg _ _)
  · intro i j
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,pairing_unitVec]
    fin_cases i <;> fin_cases j <;>
      norm_num [C,φ,s,f,h0,h1,h2,h12,symm_entry hb 1 0,symm_entry hb 2 0,
        symm_entry hb 2 1,symm_entry hb 3 0,symm_entry hb 3 1,symm_entry hb 3 2] <;>
      field_simp <;> linarith only [he]

/-- The two conditions for a degenerate triple of segment probes after relabelling. -/
theorem two_probes (hb : B.IsSymm) (hn : Nonnegative B) (hz : ThreeProbes B)
    (hp : 0 < B 0 1) (h12 : B 1 2 = 0) :
    IsMixedArea B ↔ B 0 1 * B 2 3 = B 0 2 * B 1 3 ∧ B 0 1 * B 3 3 ≤ 2*B 0 3 * B 1 3 := by
  constructor
  · intro h
    have hh : Realized B := (isMixedArea_iff_matrix hb).mp h
    exact ⟨hh.triangle.eq_xy h12, by linarith only [hh.plucker 0 1 3 3]⟩
  · rintro ⟨he,ha⟩
    exact (two_probes_realize hb hn hz hp h12 he ha).isMixed

end Planar

end
end DegenerateProbes

end Papers.HeineShephard
