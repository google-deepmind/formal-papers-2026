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

public import Papers.HeineShephard.Reduction.CubicBodies
public import Papers.HeineShephard.Reduction.Polar
public import Papers.HeineShephard.VolumePolynomial.HigherLiftCoefficients
public import Papers.HeineShephard.VolumePolynomial.HigherLiftCoordinates
public import Papers.HeineShephard.VolumePolynomial.SlopeAtomKernel

namespace Papers.HeineShephard

/-! Elementary planar linear maps and centered segments used in the
projection formulas. -/

@[expose] public section PlanarMaps
noncomputable section

open VolumePolynomials VolumePolynomials.BodySupport
open MeasureTheory
open scoped Pointwise

namespace Arithmetic

/-- Horizontal coordinate as a continuous linear functional. -/
def xAxis : L2 := ContinuousLinearMap.fst ℝ ℝ ℝ
/-- Vertical coordinate as a continuous linear functional. -/
def yAxis : L2 := ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem xAxis_apply (x : P2) : xAxis x = x.1 := rfl
@[simp] theorem yAxis_apply (x : P2) : yAxis x = x.2 := rfl

/-- Breadth of the planar body in the vertical direction. -/
def ht (K : K2) : ℝ := breadth K yAxis

theorem ht_nonneg (K : K2) : 0 ≤ ht K := breadth_nonneg _ _

theorem ht_volume (K : K2) : volume.real (Prod.snd '' (K : Set P2)) = ht K :=
  breadth_volume K yAxis

/-- Planar linear map sending (x,y) to (x+ay,by). -/
def tilt (a b : ℝ) : P2 →L[ℝ] P2 where
  toFun x := (x.1 + a * x.2, b * x.2)
  map_add' x y := by ext <;> simp [mul_add, add_assoc, add_left_comm]
  map_smul' r x := by ext <;> simp [mul_add, mul_left_comm]
  cont := by fun_prop

@[simp] theorem tilt_apply (a b : ℝ) (x : P2) :
    tilt a b x = (x.1 + a * x.2, b * x.2) := rfl

theorem tilt_det (a b : ℝ) : LinearMap.det (tilt a b).toLinearMap = b := by
  have h : (tilt a b).toLinearMap = PlanarExtrusion.frameMap (1,0) (a,b) := by
    ext <;> simp [PlanarExtrusion.frameMap, mul_comm]
  rw [h, PlanarExtrusion.frameMap_det]
  simp [PlanarExtrusion.determinant]

theorem tilt_comp (a b c d : ℝ) :
    (tilt a b).comp (tilt c d) = tilt (c+a*d) (b*d) := by
  ext <;> simp

@[simp] theorem tilt_id : tilt 0 1 = ContinuousLinearMap.id ℝ P2 := by
  ext <;> simp

theorem area_tilt (K : K2) (a b : ℝ) :
    area (mapBody (tilt a b) K) = |b| * area K := by
  rw [area_map, tilt_det]

theorem polar_tilt (K L : K2) (a b : ℝ) :
    polar (mapBody (tilt a b) K) (mapBody (tilt a b) L) = |b| * polar K L := by
  rw [polar_map, tilt_det]

theorem ht_tilt (K : K2) (a b : ℝ) :
    ht (mapBody (tilt a b) K) = |b| * ht K := by
  rw [ht, ht, breadth_map, ← breadth_scale]
  rfl

theorem support_bar (v : P2) (l : L2) :
    support (bar v) l = |l v| / 2 := by
  obtain ⟨x,hx,ex⟩ := exists_support (bar v) l
  apply le_antisymm
  · rw [← ex]
    obtain ⟨t,ht,rfl⟩ := bar_mem.mp hx
    rw [map_smul, smul_eq_mul]
    have hs : |t| ≤ 1/2 := abs_le.mpr ht
    apply (le_abs_self _).trans
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg (l v))]
  · by_cases h : 0 ≤ l v
    · have hx' := le_support (bar v) l (bar_mem.mpr
        ⟨1/2, by constructor <;> norm_num, rfl⟩)
      rw [map_smul, smul_eq_mul] at hx'
      rw [abs_of_nonneg h]
      linarith
    · have hx' := le_support (bar v) l (bar_mem.mpr
        ⟨-(1/2), by constructor <;> norm_num, rfl⟩)
      rw [map_smul, smul_eq_mul] at hx'
      rw [abs_of_neg (lt_of_not_ge h)]
      linarith

theorem breadth_bar (v : P2) (l : L2) : breadth (bar v) l = |l v| := by
  rw [breadth, support_bar, support_bar, neg_apply, abs_neg]
  ring

theorem bar_scale (r : ℝ) (v : P2) : bar (r • v) = |r| • bar v := by
  apply MixedVolume.SeriesSupport.ext
  intro l
  rw [MixedVolume.SeriesSupport.support_smul _ _ (abs_nonneg _), support_bar, support_bar,
    map_smul, smul_eq_mul, abs_mul]
  ring

theorem bar_inside {K : K2} {p q : P2} (hp : p ∈ K) (hq : q ∈ K) :
    ((translateBody ((1/2:ℝ) • (p+q)) (bar (p-q))) : Set P2) ⊆ K := by
  rw [coe_translateBody]
  rintro x ⟨y,hy,rfl⟩
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := bar_mem.mp hy
  have he := K.convex hp hq (show 0 ≤ 1/2+t by linarith)
    (show 0 ≤ 1/2-t by linarith) (by ring)
  change (1/2:ℝ) • (p+q) +ᵥ (t • (p-q)) ∈ K
  rw [vadd_eq_add, show (1/2:ℝ) • (p+q) + t • (p-q) =
    (1/2+t) • p + (1/2-t) • q by module]
  exact he

theorem polar_endpoint {K : K2} {p q : P2} (hp : p ∈ K) (hq : q ∈ K) (L : K2) :
    breadth L (detDir (p-q)) ≤ polar K L := by
  have h := polar_mono_left (bar_inside hp hq) L
  rwa [polar_translate_left, bar_polar] at h

end Arithmetic

end
end PlanarMaps

/-! The two coordinate planes in three dimensions. -/

@[expose] public section CrossTriples
noncomputable section

open Module VolumePolynomials VolumePolynomials.Holonomy MeasureTheory
open scoped Pointwise

namespace Arithmetic

/-- Real three-dimensional coordinate space. -/
abbrev P3 := Space 3
/-- Convex body in the three-dimensional coordinate space. -/
abbrev K3 := Body 3

theorem dim3 : finrank ℝ P3 = 3 := by simp [P3,Space]

/-- Planar body embedded in the xz-coordinate plane. -/
def Bplane (K : K2) : K3 := mapBody embedXZ K
/-- Planar body embedded in the xy-coordinate plane. -/
def Cplane (K : K2) : K3 := mapBody embedXY K

theorem Bplane_add (K L : K2) : Bplane K + Bplane L = Bplane (K+L) :=
  (mapBody_add _ _ _).symm

theorem Cplane_add (K L : K2) : Cplane K + Cplane L = Cplane (K+L) :=
  (mapBody_add _ _ _).symm

theorem map_zero_body {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) : mapBody f 0 = 0 :=
  map_zero (mapBodyHom f)

theorem map_id_body {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ConvexBody E) : mapBody (ContinuousLinearMap.id ℝ E) K = K := by
  apply ConvexBody.ext
  rw [coe_mapBody]
  exact Set.image_id _

@[simp] theorem Bplane_zero : Bplane 0 = 0 := map_zero_body _
@[simp] theorem Cplane_zero : Cplane 0 = 0 := map_zero_body _

theorem ht_add (K L : K2) : ht (K+L) = ht K + ht L := breadth_add K L _

@[simp] theorem ht_zero : ht 0 = 0 := by
  have h := ht_add 0 0
  rw [add_zero] at h
  linarith

@[simp] theorem area_zero : area 0 = 0 := by
  have h := polar_self 0
  rw [polar_zero_left] at h
  linarith

theorem plane_sum (K L : K2) :
    volume.real ((Bplane K + Cplane L : K3) : Set P3) =
      area K * ht L + ht K * area L := by
  let T := (coordinateExtract 0).toContinuousLinearEquiv
  have hT : MeasurePreserving T volume volume := coordinateExtract_measurePreserving _
  have hB : T.toContinuousLinearMap.comp embedXZ = CrossPlaneVolume.secondPlane := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have hC : T.toContinuousLinearMap.comp embedXY = CrossPlaneVolume.firstPlane := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have he : T '' ((Bplane K + Cplane L : K3) : Set P3) =
      CrossPlaneVolume.planeSum (L : Set P2) (K : Set P2) := by
    change ((mapBody T.toContinuousLinearMap (Bplane K + Cplane L)) : Set (ℝ × P2)) = _
    rw [Bplane, Cplane, mapBody_add, mapBody_comp, mapBody_comp, hB, hC, add_comm]
    rfl
  rw [← ProductExtrusion.realVolume_image_of_measurePreserving T hT, he,
    CrossPlaneVolume.realVolume_planeSum L.isCompact K.isCompact L.convex K.convex]
  change area L * volume.real (Prod.snd '' (K : Set P2)) +
    volume.real (Prod.snd '' (L : Set P2)) * area K = _
  rw [ht_volume, ht_volume]
  ring

theorem volume_Bplane (K : K2) : volume.real (Bplane K : Set P3) = 0 := by
  simpa using plane_sum K 0

theorem volume_Cplane (K : K2) : volume.real (Cplane K : Set P3) = 0 := by
  simpa using plane_sum 0 K

theorem triple_BBB (K L U : K2) : triple (Bplane K) (Bplane L) (Bplane U) = 0 := by
  simp only [triple_difference dim3, Bplane_add, volume_Bplane]
  ring

theorem triple_CCC (K L U : K2) : triple (Cplane K) (Cplane L) (Cplane U) = 0 := by
  simp only [triple_difference dim3, Cplane_add, volume_Cplane]
  ring

theorem triple_BBC (K L U : K2) :
    triple (Bplane K) (Bplane L) (Cplane U) = polar K L * ht U := by
  simp only [triple_difference dim3, Bplane_add, volume_Bplane, volume_Cplane, plane_sum,
    ht_add, area_plus]
  ring

theorem triple_CCB (K L U : K2) :
    triple (Cplane K) (Cplane L) (Bplane U) = polar K L * ht U := by
  have h (X : K2) : volume.real ((Cplane X + Bplane U : K3) : Set P3) =
      area U * ht X + ht U * area X := by rw [add_comm, plane_sum]
  simp only [triple_difference dim3, Cplane_add, volume_Bplane, volume_Cplane, h,
    ht_add, area_plus]
  ring

end Arithmetic

end
end CrossTriples

/-! Projection along a reference segment. We put its lower endpoint at
the origin, as translations of the individual bodies do not affect the
mixed volumes. -/

@[expose] public section Spoke
noncomputable section

open VolumePolynomials VolumePolynomials.Holonomy MeasureTheory
open scoped Pointwise

namespace Arithmetic

/-- Segment joining the origin to the specified three-dimensional vector. -/
def spoke (v : P3) : K3 := segmentBody 0 v

theorem spoke_origin (a b : P3) : segmentBody a b = translateBody a (spoke (b-a)) := by
  simp [spoke]

theorem spoke_neg (v : P3) : spoke (-v) = translateBody (-v) (spoke v) := by
  rw [spoke, spoke, translate_segmentBody, add_zero, neg_add_cancel]
  exact body_eq_segmentBody (segment_symm _ _ _)

theorem spoke_image (T : P3 →L[ℝ] P3) (v : P3) : mapBody T (spoke v) = spoke (T v) := by
  rw [spoke, map_segmentBody, map_zero, spoke]

theorem bar_as_segment (v : P2) :
    bar v = translateBody ((-(1/2):ℝ) • v) (segmentBody 0 v) := by
  apply ConvexBody.ext
  change PlanarExtrusion.centeredSegment v = _
  rw [PlanarExtrusion.centeredSegment_eq_translate, translateBody, ConvexBody.coe_add,
    coe_pointBody, coe_segmentBody, segment_eq_image]
  simp only [smul_zero, zero_add]
  rfl

theorem polar_segment (K : K2) (v : P2) :
    polar K (segmentBody 0 v) = breadth K (detDir v) := by
  rw [← polar_bar, bar_as_segment, polar_translate_right]

theorem polar_segments (v w : P2) :
    polar (segmentBody 0 v) (segmentBody 0 w) = |v.1 * w.2 - v.2 * w.1| := by
  rw [← polar_bars, bar_as_segment, bar_as_segment, polar_translate_left, polar_translate_right]

/-- Projection to the planar component after the chosen linear coordinate change. -/
def quotient (T : P3 ≃L[ℝ] (ℝ × P2)) : P3 →L[ℝ] P2 :=
  (ContinuousLinearMap.snd ℝ ℝ P2).comp T.toContinuousLinearMap

theorem spoke_extrusion (T : P3 ≃L[ℝ] (ℝ × P2)) (hT : MeasurePreserving T volume volume)
    {v : P3} {c : ℝ} (hv : T v = (c, 0)) (hc : 0 ≤ c) (K : K3) :
    volume.real ((K + spoke v : K3) : Set P3) =
      volume.real (K : Set P3) + c * area (mapBody (quotient T) K) := by
  have h := ProductExtrusion.realVolume_add_origin_segment_nonneg T hT K.isCompact K.convex
    hv hc (zero_le_one : (0 : ℝ) ≤ 1)
  rw [one_mul, PlanarExtrusion.projection, Set.image_image] at h
  rw [spoke, ConvexBody.coe_add, coe_segmentBody, segment_eq_image]
  simp only [smul_zero, zero_add]
  exact h

theorem triple_spoke (T : P3 ≃L[ℝ] (ℝ × P2)) (hT : MeasurePreserving T volume volume)
    {v : P3} {c : ℝ} (hv : T v = (c, 0)) (hc : 0 ≤ c) (K L : K3) :
    triple K L (spoke v) = c * polar (mapBody (quotient T) K) (mapBody (quotient T) L) := by
  have h := spoke_extrusion T hT hv hc (0 : K3)
  have hz : volume.real ((0:K3) : Set P3) = 0 := by
    simpa using volume_Bplane (0 : K2)
  rw [zero_add, hz, map_zero_body, area_zero, mul_zero, zero_add] at h
  rw [triple_difference dim3, spoke_extrusion T hT hv hc, spoke_extrusion T hT hv hc,
    spoke_extrusion T hT hv hc, h, mapBody_add, area_plus]
  ring

end Arithmetic

end
end Spoke

/-! Mixed-volume coefficients with arbitrary segment vectors. These
formulas first detect the two transverse coordinates, and then recover
the mixed areas in the quotient planes. -/

@[expose] public section Projection
noncomputable section
open VolumePolynomials VolumePolynomials.Holonomy

namespace Arithmetic

/-- Projection in the frame determined by the indicated pivot coordinate and point. -/
def along (i : Fin 3) (p : P2) : P3 →L[ℝ] P2 := quotient (projectionFrame i p)

theorem along_apply (i : Fin 3) (p : P2) (v : P3) :
    along i p v = (v (i.succAbove 0), v (i.succAbove 1)) - v i • p := rfl

theorem along_z (p : P2) (v : P3) :
    along 2 p v = (v 0 - v 2 * p.1, v 1 - v 2 * p.2) := rfl

theorem along_y (p : P2) (v : P3) :
    along 1 p v = (v 0 - v 1 * p.1, v 2 - v 1 * p.2) := rfl

theorem triple_along (K L : K3) (i : Fin 3) (p : P2) {v : P3}
    (hv : along i p v = 0) :
    triple K L (spoke v) = |v i| * polar (mapBody (along i p) K) (mapBody (along i p) L) := by
  have hf : projectionFrame i p v = (v i,0) := Prod.ext rfl hv
  rcases le_total 0 (v i) with h|h
  · rw [abs_of_nonneg h]
    exact triple_spoke _ (projectionFrame_measurePreserving i p) hf h K L
  · have hn : projectionFrame i p (-v) = (-v i,0) := by rw [map_neg, hf]; simp
    rw [abs_of_nonpos h, ← triple_translate₃ K L (spoke v) (-v), ← spoke_neg]
    exact triple_spoke _ (projectionFrame_measurePreserving i p) hn (neg_nonneg.mpr h) K L

theorem along_z_C (p : P2) (K : K2) : mapBody (along 2 p) (Cplane K) = K := by
  have he : (along 2 p).comp embedXY = ContinuousLinearMap.id ℝ P2 := by
    apply ContinuousLinearMap.ext
    intro x
    simp [along_z, embedXY]
  rw [Cplane, mapBody_comp, he, map_id_body]

theorem along_y_B (p : P2) (K : K2) : mapBody (along 1 p) (Bplane K) = K := by
  have he : (along 1 p).comp embedXZ = ContinuousLinearMap.id ℝ P2 := by
    apply ContinuousLinearMap.ext
    intro x
    simp [along_y, embedXZ]
  rw [Bplane, mapBody_comp, he, map_id_body]

theorem triple_CCs (K L : K2) (v : P3) :
    triple (Cplane K) (Cplane L) (spoke v) = |v 2| * polar K L := by
  by_cases h : v 2 = 0
  · have hv : spoke v = Cplane (segmentBody 0 (v 0,v 1)) := by
      have h' : embedXY (v 0,v 1) = v := by
        ext i
        fin_cases i <;> simp [embedXY, h]
      rw [Cplane, map_segmentBody, map_zero, h', spoke]
    rw [hv, triple_CCC, h, abs_zero, zero_mul]
  · let p : P2 := (v 0 / v 2, v 1 / v 2)
    have hv : along 2 p v = 0 := by
      rw [along_z]
      ext <;> simp [p] <;> field_simp <;> ring
    rw [triple_along _ _ _ _ hv, along_z_C, along_z_C]

theorem triple_BBs (K L : K2) (v : P3) :
    triple (Bplane K) (Bplane L) (spoke v) = |v 1| * polar K L := by
  by_cases h : v 1 = 0
  · have hv : spoke v = Bplane (segmentBody 0 (v 0,v 2)) := by
      have h' : embedXZ (v 0,v 2) = v := by
        ext i
        fin_cases i <;> simp [embedXZ, h]
      rw [Bplane, map_segmentBody, map_zero, h', spoke]
    rw [hv, triple_BBB, h, abs_zero, zero_mul]
  · let p : P2 := (v 0 / v 1, v 2 / v 1)
    have hv : along 1 p v = 0 := by
      rw [along_y]
      ext <;> simp [p] <;> field_simp <;> ring
    rw [triple_along _ _ _ _ hv, along_y_B, along_y_B]

/-- Reference vector with coordinates (−a,−b,1). -/
def refVec (a b : ℝ) : P3 := ![-a,-b,1]
/-- Segment from the origin to the reference vector. -/
def ref (a b : ℝ) : K3 := spoke (refVec a b)
/-- Distinguished reference segment with parameters zero and one. -/
abbrev central : K3 := ref 0 1

/-- Planar projection along the reference direction with third coordinate one. -/
def proj (a b : ℝ) := along 2 (-a,-b)

@[simp] theorem proj_apply (a b : ℝ) (v : P3) :
    proj a b v = (v 0+a*v 2, v 1+b*v 2) := by
  simp [proj, along_z, mul_comm]

theorem proj_C (a b : ℝ) (K : K2) : mapBody (proj a b) (Cplane K) = K :=
  along_z_C _ _

theorem proj_B (a b : ℝ) (K : K2) :
    mapBody (proj a b) (Bplane K) = mapBody (tilt a b) K := by
  have he : (proj a b).comp embedXZ = tilt a b := by
    apply ContinuousLinearMap.ext
    intro x
    simp [embedXZ]
  rw [Bplane, mapBody_comp, he]

theorem proj_ref (a b c d : ℝ) :
    mapBody (proj a b) (ref c d) = segmentBody 0 (a-c,b-d) := by
  rw [ref, spoke, map_segmentBody, map_zero]
  simp [refVec, sub_eq_add_neg, add_comm]

theorem triple_ref (K L : K3) (a b : ℝ) :
    triple K L (ref a b) = polar (mapBody (proj a b) K) (mapBody (proj a b) L) := by
  have hv : proj a b (refVec a b) = 0 := by simp [refVec]
  have h := triple_along K L 2 (-a,-b) hv
  rwa [show refVec a b 2 = 1 from rfl, abs_one, one_mul] at h

theorem triple_BCr (K L : K2) (a b : ℝ) :
    triple (Bplane K) (Cplane L) (ref a b) = polar L (mapBody (tilt a b) K) := by
  rw [triple_ref, proj_B, proj_C, polar_comm]

theorem triple_BCI (K L : K2) :
    triple (Bplane K) (Cplane L) central = polar K L := by
  rw [central, triple_BCr, tilt_id, map_id_body, polar_comm]

theorem triple_BBr (K L : K2) (a b : ℝ) :
    triple (Bplane K) (Bplane L) (ref a b) = |b| * polar K L := by
  rw [triple_ref, proj_B, proj_B, polar_tilt]

theorem triple_CCr (K L : K2) (a b : ℝ) :
    triple (Cplane K) (Cplane L) (ref a b) = polar K L := by
  rw [triple_ref, proj_C, proj_C]

theorem triple_Crr (K : K2) (a b c d : ℝ) :
    triple (Cplane K) (ref c d) (ref a b) = breadth K (detDir (a-c,b-d)) := by
  rw [triple_ref, proj_C, proj_ref, polar_segment]

theorem triple_Brr (K : K2) (a b c d : ℝ) :
    triple (Bplane K) (ref c d) (ref a b) =
      breadth (mapBody (tilt a b) K) (detDir (a-c,b-d)) := by
  rw [triple_ref, proj_B, proj_ref, polar_segment]

theorem triple_rrr (a b c d f g : ℝ) :
    triple (ref c d) (ref f g) (ref a b) = |(a-c)*(b-g) - (b-d)*(a-f)| := by
  rw [triple_ref, proj_ref, proj_ref, polar_segments]

end Arithmetic

end
end Projection

/-!
# The reference-segment cubic table

The two planar groups have one variable each per state. A reference
variable with numerical label a is intended to be the segment in
direction (-a,-q,1), while I is in direction (0,-1,1). The entire
construction also covers the four-variable section with q equal to one.
-/

@[expose] public section Diagram
noncomputable section

namespace Arithmetic

/-- Labels for two state families, a family of reference segments and the central segment. -/
inductive Label (σ τ : Type)
  | B : σ → Label σ τ
  | C : σ → Label σ τ
  | S : τ → Label σ τ
  | I : Label σ τ
  deriving DecidableEq

namespace Label

variable {σ τ : Type}

/-- Decompose labels into two state copies and an optional reference index. -/
def split : Label σ τ ≃ (σ ⊕ σ ⊕ Option τ) where
  toFun
    | .B i => .inl i
    | .C i => .inr (.inl i)
    | .S a => .inr (.inr (some a))
    | .I => .inr (.inr none)
  invFun
    | .inl i => .B i
    | .inr (.inl i) => .C i
    | .inr (.inr (some a)) => .S a
    | .inr (.inr none) => .I
  left_inv x := by cases x <;> rfl
  right_inv := by rintro (i|i|(_|a)) <;> rfl

instance [Fintype σ] [Fintype τ] : Fintype (Label σ τ) :=
  Fintype.ofEquiv _ split.symm

theorem card [Fintype σ] [Fintype τ] :
    Fintype.card (Label σ τ) = 2 * Fintype.card σ + Fintype.card τ + 1 := by
  rw [Fintype.card_congr split, Fintype.card_sum, Fintype.card_sum, Fintype.card_option]
  omega

end Label

/-- Scalar data specifying the cubic table of the calibrated three-dimensional configuration. -/
structure Diagram (σ τ R : Type) where
  /-- Common vertical scale of the reference transformations. -/
  q : R
  /-- Horizontal tilt parameter for each reference segment. -/
  label : τ → R
  /-- Vertical breadth of each planar state. -/
  height : σ → R
  /-- Table of doubled mixed areas for pairs of planar states. -/
  mix : σ → σ → R
  /-- State breadths in the normals prescribed by the reference labels. -/
  breadth : τ → σ → R
  /-- Doubled mixed areas pairing a state with a tilted state. -/
  cross : σ → τ → σ → R

namespace Diagram

variable {σ τ R : Type} [Field R] [LinearOrder R]

/-- The entries are six times the ordinary three-dimensional mixed
volumes, so an entry with two equal labels contributes half its value to
the corresponding monomial. -/
def table (D : Diagram σ τ R) : Table (Label σ τ) R
  | .B _, .B _, .B _ => 0
  | .B i, .B j, .C k => D.mix i j * D.height k
  | .B i, .B j, .S _ => D.q * D.mix i j
  | .B i, .B j, .I => D.mix i j
  | .B i, .C k, .B j => D.mix i j * D.height k
  | .B i, .C j, .C k => D.mix j k * D.height i
  | .B i, .C j, .S a => D.cross j a i
  | .B i, .C j, .I => D.mix i j
  | .B i, .S _, .B j => D.q * D.mix i j
  | .B i, .S a, .C j => D.cross j a i
  | .B i, .S a, .S b => |D.label a - D.label b| * (D.q * D.height i)
  | .B i, .S a, .I => D.breadth a i
  | .B i, .I, .B j => D.mix i j
  | .B i, .I, .C j => D.mix i j
  | .B i, .I, .S a => D.breadth a i
  | .B _, .I, .I => 0
  | .C k, .B i, .B j => D.mix i j * D.height k
  | .C j, .B i, .C k => D.mix j k * D.height i
  | .C j, .B i, .S a => D.cross j a i
  | .C j, .B i, .I => D.mix i j
  | .C j, .C k, .B i => D.mix j k * D.height i
  | .C _, .C _, .C _ => 0
  | .C i, .C j, .S _ => D.mix i j
  | .C i, .C j, .I => D.mix i j
  | .C j, .S a, .B i => D.cross j a i
  | .C i, .S _, .C j => D.mix i j
  | .C i, .S a, .S b => |D.label a - D.label b| * D.height i
  | .C i, .S a, .I => D.breadth a i
  | .C j, .I, .B i => D.mix i j
  | .C i, .I, .C j => D.mix i j
  | .C i, .I, .S a => D.breadth a i
  | .C _, .I, .I => 0
  | .S _, .B i, .B j => D.q * D.mix i j
  | .S a, .B i, .C j => D.cross j a i
  | .S a, .B i, .S b => |D.label a - D.label b| * (D.q * D.height i)
  | .S a, .B i, .I => D.breadth a i
  | .S a, .C j, .B i => D.cross j a i
  | .S _, .C i, .C j => D.mix i j
  | .S a, .C i, .S b => |D.label a - D.label b| * D.height i
  | .S a, .C i, .I => D.breadth a i
  | .S a, .S b, .B i => |D.label a - D.label b| * (D.q * D.height i)
  | .S a, .S b, .C i => |D.label a - D.label b| * D.height i
  | .S _, .S _, .S _ => 0
  | .S a, .S b, .I => (D.q - 1) * |D.label a - D.label b|
  | .S a, .I, .B i => D.breadth a i
  | .S a, .I, .C i => D.breadth a i
  | .S a, .I, .S b => (D.q - 1) * |D.label a - D.label b|
  | .S _, .I, .I => 0
  | .I, .B i, .B j => D.mix i j
  | .I, .B i, .C j => D.mix i j
  | .I, .B i, .S a => D.breadth a i
  | .I, .B _, .I => 0
  | .I, .C j, .B i => D.mix i j
  | .I, .C i, .C j => D.mix i j
  | .I, .C i, .S a => D.breadth a i
  | .I, .C _, .I => 0
  | .I, .S a, .B i => D.breadth a i
  | .I, .S a, .C i => D.breadth a i
  | .I, .S a, .S b => (D.q - 1) * |D.label a - D.label b|
  | .I, .S _, .I => 0
  | .I, .I, .B _ => 0
  | .I, .I, .C _ => 0
  | .I, .I, .S _ => 0
  | .I, .I, .I => 0

theorem symmetric {D : Diagram σ τ R} (hm : ∀ i j, D.mix i j = D.mix j i) :
    TableSymm D.table := by
  constructor <;> intro i j k <;> cases i <;> cases j <;> cases k <;>
    simp only [table,hm,abs_sub_comm]

theorem repeated_I (D : Diagram σ τ R) (j : Label σ τ) : D.table .I .I j = 0 := by
  cases j <;> rfl

theorem repeated_S [IsStrictOrderedRing R] (D : Diagram σ τ R) (a : τ) (j : Label σ τ) :
    D.table (.S a) (.S a) j = 0 := by
  cases j <;> simp [table]

theorem squarefree {D : Diagram σ τ R} (hm : ∀ i j, D.mix i j = D.mix j i)
    {n : ℕ} (u : Fin n ≃ Label σ τ) :
    SquarefreeAt (u.symm .I) (cubic u D.table) :=
  cubic_squarefree (symmetric hm) D.repeated_I

end Diagram

end Arithmetic

end
end Diagram

/-! Symmetry reduces the cubic table to the twenty possible multisets
of the four kinds of variables. -/

@[expose] public section LabelInduction
noncomputable section

namespace Arithmetic.Label

theorem check_triples {σ τ : Type}
    (P : Label σ τ → Label σ τ → Label σ τ → Prop)
    (swap : ∀ {i j k}, P j i k → P i j k)
    (flip : ∀ {i j k}, P i k j → P i j k)
    (hBBB : ∀ i j k, P (.B i) (.B j) (.B k))
    (hBBC : ∀ i j k, P (.B i) (.B j) (.C k))
    (hBBS : ∀ i j k, P (.B i) (.B j) (.S k))
    (hBBI : ∀ i j, P (.B i) (.B j) .I)
    (hBCC : ∀ i j k, P (.B i) (.C j) (.C k))
    (hBCS : ∀ i j k, P (.B i) (.C j) (.S k))
    (hBCI : ∀ i j, P (.B i) (.C j) .I)
    (hBSS : ∀ i j k, P (.B i) (.S j) (.S k))
    (hBSI : ∀ i j, P (.B i) (.S j) .I)
    (hBII : ∀ i, P (.B i) .I .I)
    (hCCC : ∀ i j k, P (.C i) (.C j) (.C k))
    (hCCS : ∀ i j k, P (.C i) (.C j) (.S k))
    (hCCI : ∀ i j, P (.C i) (.C j) .I)
    (hCSS : ∀ i j k, P (.C i) (.S j) (.S k))
    (hCSI : ∀ i j, P (.C i) (.S j) .I)
    (hCII : ∀ i, P (.C i) .I .I)
    (hSSS : ∀ i j k, P (.S i) (.S j) (.S k))
    (hSSI : ∀ i j, P (.S i) (.S j) .I)
    (hSII : ∀ i, P (.S i) .I .I)
    (hIII : P .I .I .I)
    : ∀ i j k, P i j k
  | .B i, .B j, .B k => hBBB i j k
  | .B i, .B j, .C k => hBBC i j k
  | .B i, .B j, .S k => hBBS i j k
  | .B i, .B j, .I => hBBI i j
  | .B i, .C j, .B k => flip (hBBC i k j)
  | .B i, .C j, .C k => hBCC i j k
  | .B i, .C j, .S k => hBCS i j k
  | .B i, .C j, .I => hBCI i j
  | .B i, .S j, .B k => flip (hBBS i k j)
  | .B i, .S j, .C k => flip (hBCS i k j)
  | .B i, .S j, .S k => hBSS i j k
  | .B i, .S j, .I => hBSI i j
  | .B i, .I, .B k => flip (hBBI i k)
  | .B i, .I, .C k => flip (hBCI i k)
  | .B i, .I, .S k => flip (hBSI i k)
  | .B i, .I, .I => hBII i
  | .C i, .B j, .B k => swap (flip (hBBC j k i))
  | .C i, .B j, .C k => swap (hBCC j i k)
  | .C i, .B j, .S k => swap (hBCS j i k)
  | .C i, .B j, .I => swap (hBCI j i)
  | .C i, .C j, .B k => flip (swap (hBCC k i j))
  | .C i, .C j, .C k => hCCC i j k
  | .C i, .C j, .S k => hCCS i j k
  | .C i, .C j, .I => hCCI i j
  | .C i, .S j, .B k => flip (swap (hBCS k i j))
  | .C i, .S j, .C k => flip (hCCS i k j)
  | .C i, .S j, .S k => hCSS i j k
  | .C i, .S j, .I => hCSI i j
  | .C i, .I, .B k => flip (swap (hBCI k i))
  | .C i, .I, .C k => flip (hCCI i k)
  | .C i, .I, .S k => flip (hCSI i k)
  | .C i, .I, .I => hCII i
  | .S i, .B j, .B k => swap (flip (hBBS j k i))
  | .S i, .B j, .C k => swap (flip (hBCS j k i))
  | .S i, .B j, .S k => swap (hBSS j i k)
  | .S i, .B j, .I => swap (hBSI j i)
  | .S i, .C j, .B k => swap (flip (swap (hBCS k j i)))
  | .S i, .C j, .C k => swap (flip (hCCS j k i))
  | .S i, .C j, .S k => swap (hCSS j i k)
  | .S i, .C j, .I => swap (hCSI j i)
  | .S i, .S j, .B k => flip (swap (hBSS k i j))
  | .S i, .S j, .C k => flip (swap (hCSS k i j))
  | .S i, .S j, .S k => hSSS i j k
  | .S i, .S j, .I => hSSI i j
  | .S i, .I, .B k => flip (swap (hBSI k i))
  | .S i, .I, .C k => flip (swap (hCSI k i))
  | .S i, .I, .S k => flip (hSSI i k)
  | .S i, .I, .I => hSII i
  | .I, .B j, .B k => swap (flip (hBBI j k))
  | .I, .B j, .C k => swap (flip (hBCI j k))
  | .I, .B j, .S k => swap (flip (hBSI j k))
  | .I, .B j, .I => swap (hBII j)
  | .I, .C j, .B k => swap (flip (swap (hBCI k j)))
  | .I, .C j, .C k => swap (flip (hCCI j k))
  | .I, .C j, .S k => swap (flip (hCSI j k))
  | .I, .C j, .I => swap (hCII j)
  | .I, .S j, .B k => swap (flip (swap (hBSI k j)))
  | .I, .S j, .C k => swap (flip (swap (hCSI k j)))
  | .I, .S j, .S k => swap (flip (hSSI j k))
  | .I, .S j, .I => swap (hSII j)
  | .I, .I, .B k => flip (swap (hBII k))
  | .I, .I, .C k => flip (swap (hCII k))
  | .I, .I, .S k => flip (swap (hSII k))
  | .I, .I, .I => hIII

end Arithmetic.Label

end
end LabelInduction

/-! Coefficients containing two or three reference segments. -/

@[expose] public section ReferencePairs
noncomputable section

namespace Arithmetic

theorem detDir_horizontal (K : K2) (a : ℝ) :
    breadth K (detDir (a,0)) = |a| * ht K := by
  have he : detDir (a,0) = a • yAxis := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  rw [he, breadth_scale, ht]

theorem triple_BSS (K : K2) (a c q : ℝ) :
    triple (Bplane K) (ref a q) (ref c q) = |a-c| * (|q| * ht K) := by
  rw [triple_Brr, sub_self, detDir_horizontal, ht_tilt, abs_sub_comm]

theorem triple_CSS (K : K2) (a c q : ℝ) :
    triple (Cplane K) (ref a q) (ref c q) = |a-c| * ht K := by
  rw [triple_Crr, sub_self, detDir_horizontal, abs_sub_comm]

theorem triple_BSI (K : K2) (a q : ℝ) :
    triple (Bplane K) (ref a q) central = breadth K (detDir (-a,1-q)) := by
  rw [central, triple_Brr, tilt_id, map_id_body, zero_sub]

theorem triple_CSI (K : K2) (a q : ℝ) :
    triple (Cplane K) (ref a q) central = breadth K (detDir (-a,1-q)) := by
  rw [central, triple_Crr, zero_sub]

theorem triple_SSI (a c q : ℝ) :
    triple (ref a q) (ref c q) central = |q-1| * |a-c| := by
  rw [central, triple_rrr, show (0-a)*(1-q) - (1-q)*(0-c) = (q-1)*(a-c) by ring, abs_mul]

theorem triple_SSS (a b c q : ℝ) :
    triple (ref a q) (ref b q) (ref c q) = 0 := by
  rw [triple_rrr]
  simp

theorem triple_repeated_ref (K : K3) (a b : ℝ) :
    triple K (ref a b) (ref a b) = 0 := by
  rw [triple_ref, proj_ref, sub_self, sub_self, polar_segment]
  exact detDir_horizontal _ 0 |>.trans (by simp)

end Arithmetic

end
end ReferencePairs

end Papers.HeineShephard
