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

public import Papers.HeineShephard.PlanarRealization.DegenerateProbes

namespace Papers.HeineShephard

/-! # Heine's obstruction from the introduction

The signature is computed by counting the eigenvalues of the Hessian.
The obstruction can also be read off from the lower bound with three probes.
-/

@[expose] public section HeineExample
noncomputable section
open Finset Matrix VolumePolynomials
namespace Planar

/-- Matrix with zero diagonal and constant off-diagonal entries c. -/
def heineMatrix (c : ℝ) : Mat 4 := Matrix.of fun i j => if i = j then 0 else c

/-- Sum of products over all unordered pairs of distinct variables. -/
def heineQuadratic (x : Vec 4) := ∑ i, ∑ j, if i < j then x i * x j else 0

theorem heineMatrix_symm (c : ℝ) : (heineMatrix c).IsSymm :=
  Matrix.IsSymm.ext fun i j => by simp [heineMatrix,eq_comm]

theorem heineMatrix_nonnegative {c : ℝ} (hc : 0 ≤ c) : Nonnegative (heineMatrix c) := by
  intro i j
  simp only [heineMatrix,Matrix.of_apply]
  split
  · exact le_rfl
  · exact hc

theorem heine_eval (c : ℝ) (x : Vec 4) : quad (heineMatrix c) x = 2*c*heineQuadratic x := by
  norm_num [quad,heineQuadratic,heineMatrix,Fin.sum_univ_four]
  ring

theorem heine_hessian (x y : Vec 4) :
    heineQuadratic (x+y) - heineQuadratic x - heineQuadratic y =
      (heineMatrix 1).toBilin'Aux x y := by
  rw [pairing_sum]
  norm_num [heineQuadratic,heineMatrix,Fin.sum_univ_four]
  ring

theorem heine_index : IndexOne (heineMatrix 1) := by
  refine ⟨∑ i : Fin 4, LinearMap.proj i,fun x hx => ?_⟩
  simp only [LinearMap.add_apply, LinearMap.proj_apply,Fin.sum_univ_four] at hx
  rw [pairing_sum]
  norm_num [heineMatrix,Fin.sum_univ_four]
  nlinarith only [congrArg (fun t : ℝ => t^2) hx,sq_nonneg (x 0),sq_nonneg (x 1),
    sq_nonneg (x 2),sq_nonneg (x 3)]

theorem heine_signature :
    ∃ h : (heineMatrix 1).IsHermitian, (univ.filter fun i => 0 < h.eigenvalues i).card = 1 ∧
      (univ.filter fun i => h.eigenvalues i < 0).card = 3 := by
  obtain ⟨h,hc⟩ := (indexOne_iff (heineMatrix_symm _)).mp heine_index
  have hd : (heineMatrix 1).det = -3 := by
    rw [Probes.probe_det (heineMatrix_symm _) (by simp [ThreeProbes,heineMatrix])]
    norm_num [D,Q,X,Y,Z,heineMatrix]
  have hn (i : Fin 4) : h.eigenvalues i ≠ 0 := by
    intro hi
    rw [← eigen_prod h,prod_eq_zero (mem_univ i) hi] at hd
    norm_num at hd
  have hp : ∃ i, 0 < h.eigenvalues i := by
    by_contra! hh
    have hn' (i) := lt_of_le_of_ne (hh i) (hn i)
    have ht := eigen_sum_nonneg h (heineMatrix_nonnegative zero_le_one)
    rw [Fin.sum_univ_four] at ht
    linarith [hn' 0,hn' 1,hn' 2,hn' 3]
  obtain ⟨i,hi⟩ := hp
  have he := le_antisymm hc (Finset.card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  refine ⟨h,he,?_⟩
  have h' := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => 0 < h.eigenvalues i)
  have he' : (univ.filter fun i => ¬ 0 < h.eigenvalues i) =
      univ.filter fun i => h.eigenvalues i < 0 := by
    ext i
    simp only [Finset.mem_filter,mem_univ,true_and,not_lt]
    exact ⟨fun hl => lt_of_le_of_ne hl (hn i),le_of_lt⟩
  rw [he,he',Finset.card_univ,Fintype.card_fin] at h'
  omega

theorem heine_unrealizable : ¬ IsMixedArea (heineMatrix (1/2)) := by
  rw [three_segments (heineMatrix_symm _) (heineMatrix_nonnegative (by norm_num))
    (by simp [ThreeProbes,heineMatrix]) (by norm_num [D,heineMatrix])]
  norm_num [ProbeBounds,Q,D,X,Y,Z,heineMatrix]

theorem heine_obstruction :
    ¬ ∃ K : Fin 4 → Body 2, ∀ t : Vec 4, (∀ i, 0 ≤ t i) →
        heineQuadratic t = volumeFunction K t := by
  rintro ⟨K,hK⟩
  apply heine_unrealizable
  exact ⟨K,fun t ht => by rw [heine_eval]; norm_num [hK t ht]⟩

end Planar

end
end HeineExample

/-! Supporting strips and area bounds for arbitrary compact convex sets. -/

@[expose] public section StripWidths
noncomputable section
open Set MeasureTheory OAI.Paper092 VolumePolynomials
open VolumePolynomials.PlanarMixedForm VolumePolynomials.PlanarCorner
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
open scoped Pointwise
namespace Planar.Probes
open Plucker

/-- Supporting strips in the coordinates X, Y, X+Y. The offset is left free. -/
def Touches (A : PlanarBody) (f : Point → ℝ) (a l : ℝ) :=
  (∀ v ∈ A, f v ∈ Icc a (a+l)) ∧ (∃ v ∈ A, f v = a) ∧ (∃ v ∈ A, f v = a+l)

/-- Prescribed doubled mixed areas against the three fixed probe segments. -/
def ThreeWidths (A : PlanarBody) (x y z : ℝ) :=
  M A U = x ∧ M A V = y ∧ M A W = z

variable {A : PlanarBody} {x y z p q r : ℝ}

theorem support_strip (A : PlanarBody) (e : Point) :
    Touches A (normal e) (-edgeSupport A (-e)) (M A (segmentBody e)) := by
  obtain ⟨a,ha,ha'⟩ := hit A (-e)
  obtain ⟨b,hb,hb'⟩ := hit A e
  unfold Hits at ha' hb'
  rw [normal_neg,neg_apply] at ha'
  rw [M_seg]
  refine ⟨fun v hv => ?_,⟨a,ha,by linarith⟩,⟨b,hb,by linarith⟩⟩
  have hl := normal_le hv (-e)
  rw [normal_neg,neg_apply] at hl
  exact ⟨by linarith,by linarith [normal_le hv e]⟩

theorem ThreeWidths.supports (h : ThreeWidths A x y z) :
    ∃ a b c, Touches A Prod.fst a x ∧ Touches A Prod.snd b y ∧
      Touches A (fun v => v.1+v.2) c z := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  refine ⟨-edgeSupport A (-(0,1)),-edgeSupport A (-(-1,0)),-edgeSupport A (-(-1,1)),?_,?_,?_⟩
  · simpa only [U,show (normal (0,1) : Point → ℝ) = Prod.fst from
      funext fun v => by simp [normal_apply]] using support_strip A (0,1)
  · simpa only [V,show (normal (-1,0) : Point → ℝ) = Prod.snd from
      funext fun v => by simp [normal_apply]] using support_strip A (-1,0)
  · simpa only [W,show (normal (-1,1) : Point → ℝ) = fun v => v.1+v.2 from
      funext fun v => by simp [normal_apply]] using support_strip A (-1,1)

/-- Bounds on the doubled area of any body with the three prescribed widths. -/
theorem ThreeWidths.bounds (h : ThreeWidths A (q + r) (p + r) (p + q)) :
    lower p q r ≤ M A A ∧ M A A ≤ 2*S p q r := by
  let K : Tuple 4 := ![W,V,U,A]
  let B : Mat 4 := Matrix.of fun i j => M (K i) (K j)
  have hr : Realized B :=
    realize_scaled K (fun _ => 1) 1 (fun _ => zero_le_one) zero_le_one
      (fun _ _ => by simp [B])
  have hn : Nonnegative B := fun _ _ => M_nonneg _ _
  have hz : ThreeProbes B := ⟨M_WW,M_VV,M_UU⟩
  have hD : D B = 1 := by norm_num [D,B,K,M_WV,M_WU,M_VU]
  have hx : X B = q+r := by
    change M W V * M U A = q+r
    rw [M_WV,one_mul,M_comm,h.1]
  have hy : Y B = p+r := by
    change M W U * M V A = p+r
    rw [M_WU,one_mul,M_comm,h.2.1]
  have hw : Z B = p+q := by
    change M W A * M V U = p+q
    rw [M_VU,mul_one,M_comm,h.2.2]
  have hh := (bounds_iff hx hy hw).mp (hr.probe_bounds hn (hD.symm ▸ zero_lt_one) hz)
  rw [hD, one_mul] at hh
  exact hh

end Planar.Probes

end
end StripWidths

/-! The maximizing hexagon as the common intersection of three centered strips. -/

@[expose] public section StripHexagon
noncomputable section
open Set MeasureTheory OAI.Paper092 VolumePolynomials
open VolumePolynomials.PlanarMixedForm VolumePolynomials.PlanarCorner
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
open scoped Pointwise
namespace Planar.Probes
open Plucker

/-- Zonotope with the three probe directions scaled by p, q and r. -/
def centralHex (p q r : ℝ) := p • U + q • V + r • W

/-- Intersection of three symmetric strips bounding the coordinates and their sum. -/
def strips (x y z : ℝ) : Set Point :=
  {a | |a.1| ≤ x/2 ∧ |a.2| ≤ y/2 ∧ |a.1+a.2| ≤ z/2}

variable {p q r : ℝ} {A : PlanarBody}

theorem mem_scaled_iff (hp : 0 ≤ p) (e v : Point) :
    v ∈ p • PlanarCorner.segmentBody e ↔ ∃ t : ℝ, |t| ≤ p/2 ∧ t • e = v := by
  constructor
  · rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
    refine ⟨p*s,?_,mul_smul _ _ _⟩
    rw [abs_mul,abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hp).trans_eq (by ring)
  · rintro ⟨t,ht,rfl⟩
    rcases hp.eq_or_lt with hp|hp
    · subst p
      rw [zero_div,abs_nonpos_iff] at ht
      subst t
      exact ⟨0,zero_mem_centeredSegment _,by simp⟩
    · refine ⟨(t/p) • e,⟨t/p,?_,rfl⟩,?_⟩
      · apply abs_le.mp
        rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
        linarith
      · dsimp only
        rw [← mul_smul,mul_div_cancel₀ _ hp.ne']

theorem centralHex_eq_strips (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (centralHex p q r : Set Point) = strips (q+r) (p+r) (p+q) := by
  ext v
  constructor
  · rintro ⟨_,⟨u,hu,w,hw,rfl⟩,z,hz,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (mem_scaled_iff hp (0,1) u).mp hu
    obtain ⟨b,hb,rfl⟩ := (mem_scaled_iff hq (-1,0) w).mp hw
    obtain ⟨c,hc,rfl⟩ := (mem_scaled_iff hr (-1,1) z).mp hz
    simp only [strips,Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,abs_le] at *
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · intro hv
    simp only [strips,Set.mem_ofPred_eq,abs_le] at hv
    let c := max (-r/2) (max (v.2-p/2) (-v.1-q/2))
    have hc : c ≤ min (r/2) (min (v.2+p/2) (-v.1+q/2)) := by
      simp only [c,max_le_iff,le_min_iff]
      repeat' first | constructor | linarith
    have h₁ : -r/2 ≤ c := le_max_left _ _
    have h₂ : v.2-p/2 ≤ c := le_max_of_le_right (le_max_left _ _)
    have h₃ : -v.1-q/2 ≤ c := le_max_of_le_right (le_max_right _ _)
    simp only [le_min_iff] at hc
    have ha : |v.2-c| ≤ p/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hb : |-v.1-c| ≤ q/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hz : |c| ≤ r/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hu := (mem_scaled_iff hp (0,1) _).mpr ⟨_,ha,rfl⟩
    have hw := (mem_scaled_iff hq (-1,0) _).mpr ⟨_,hb,rfl⟩
    have hv' := (mem_scaled_iff hr (-1,1) _).mpr ⟨_,hz,rfl⟩
    refine ⟨_,⟨_,hu,_,hw,rfl⟩,_,hv',?_⟩
    ext <;> simp

/-- The upper bound is attained by the centered intersection, including
degenerate hexagons when one or more of p,q,r vanish. -/
theorem centralHex_maximum (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    ThreeWidths (centralHex p q r) (q+r) (p+r) (p+q) ∧
      M (centralHex p q r) (centralHex p q r) = 2*S p q r ∧
      ∀ A, ThreeWidths A (q+r) (p+r) (p+q) → M A A ≤ M (centralHex p q r) (centralHex p q r) := by
  let H := centralHex p q r
  have h (B) : M H B = p*M U B + q*M V B + r*M W B := by
    rw [show H = p • U + q • V + r • W by rfl,M_add, M_add, M_scale _ _ hp,
      M_scale _ _ hq, M_scale _ _ hr]
  have hu : M H U = q+r := by rw [h,M_UU,M_VU,M_WU]; ring
  have hv : M H V = p+r := by rw [h,M_UV,M_VV,M_WV]; ring
  have hw : M H W = p+q := by rw [h,M_UW,M_VW,M_WW]; ring
  have he : M H H = 2*S p q r := by
    rw [h,M_comm U,M_comm V,M_comm W,hu,hv,hw,S]
    ring
  exact ⟨⟨hu,hv,hw⟩,he,fun _ hA => hA.bounds.2.trans_eq he.symm⟩

end Planar.Probes

end
end StripHexagon

/-! An explicit minimizing triangle or parallelogram touches each of its six supporting lines. -/

@[expose] public section StripMinimum
noncomputable section
open Set MeasureTheory OAI.Paper092 VolumePolynomials
open VolumePolynomials.PlanarMixedForm VolumePolynomials.PlanarCorner
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
open scoped Pointwise
namespace Planar.Probes
open Plucker

/-- Minkowski sum of the segments in directions a and b. -/
def para (a b : Point) := PlanarCorner.segmentBody a + PlanarCorner.segmentBody b

theorem para_values (a b : Point) :
    ThreeWidths (para a b) (|a.1|+|b.1|) (|a.2|+|b.2|) (|a.1+a.2|+|b.1+b.2|) ∧
    M (para a b) (para a b) = 2 * |determinant a b| := by
  constructor
  · unfold ThreeWidths para
    simp [U,V,W,M_add,M_seg_seg,determinant,sub_eq_add_neg]
  · rw [para,M_add,M_comm _ (_+_),M_add,M_comm _ (_+_),M_add]
    simp only [M_seg_seg,det_swap b a,abs_neg]
    have hz (x : Point) : determinant x x = 0 := by unfold determinant; ring
    rw [hz,hz,abs_zero]
    ring

/-- Triangle image or parallelogram with the prescribed probe widths and doubled area. -/
def Candidate (p q r a : ℝ) : Prop :=
  ∃ A : PlanarBody, ((∃ u v, A = mapBody (frame u v) unitTriangle) ∨ (∃ u v, A = para u v)) ∧
    ThreeWidths A (q+r) (p+r) (p+q) ∧ M A A = a

variable {p q r : ℝ}

theorem center_candidate (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    Candidate p q r (S p q r) := by
  let a : Point := (q+r,-r)
  let b : Point := (q,p)
  refine ⟨mapBody (frame a b) unitTriangle,Or.inl ⟨_,_,rfl⟩,?_,?_⟩
  · simp only [ThreeWidths,U,V,W,tri_probe,normal_apply,a,b,one_mul,zero_mul,
      neg_mul,sub_zero,zero_sub,neg_neg,sub_neg_eq_add]
    rw [zero_add,osc_swap,osc_order hq (le_add_of_nonneg_right hr),osc_span (neg_nonpos.mpr hr) hp,
      sub_neg_eq_add,add_sub_cancel_right,add_comm q p,osc_order hq (le_add_of_nonneg_left hp)]
    exact ⟨rfl,rfl,rfl⟩
  · rw [tri_area,show determinant a b = S p q r by unfold a b determinant S; ring,
      abs_of_nonneg (by unfold S; positivity)]

theorem para_candidate (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    Candidate p q r (2*p*(q+r)) ∧ Candidate p q r (2*q*(p+r)) ∧ Candidate p q r (2*r*(p+q)) := by
  refine ⟨⟨_,.inr ⟨(q+r,-r),(0,p),rfl⟩,?_⟩,⟨_,.inr ⟨(-r,p+r),(q,0),rfl⟩,?_⟩,
    ⟨_,.inr ⟨(q,p),(r,-r),rfl⟩,?_⟩⟩
  · have h := para_values (q+r,-r) (0,p)
    simp only [abs_of_nonneg hp,abs_of_nonneg (add_nonneg hq hr),abs_neg,abs_zero,
      abs_of_nonneg hr,add_zero,zero_add,add_neg_cancel_right,abs_of_nonneg hq,
      add_comm q p,add_comm r p,determinant,mul_zero,sub_zero,
      abs_of_nonneg (mul_nonneg (add_nonneg hq hr) hp)] at h
    exact ⟨h.1,h.2.trans (by ring)⟩
  · have h := para_values (-r,p+r) (q,0)
    rw [show determinant (-r,p+r) (q,0) = -((p+r)*q) by unfold determinant; ring] at h
    simp only [abs_of_nonneg hq,abs_of_nonneg (add_nonneg hp hr),abs_neg,abs_zero,
      abs_of_nonneg hr,add_zero,show -r+(p+r) = p by ring,abs_of_nonneg hp,
      add_comm r q,abs_of_nonneg (mul_nonneg (add_nonneg hp hr) hq)] at h
    exact ⟨h.1,h.2.trans (by ring)⟩
  · have h := para_values (q,p) (r,-r)
    rw [show determinant (q,p) (r,-r) = -(r*(p+q)) by unfold determinant; ring] at h
    simp only [abs_of_nonneg hq,abs_of_nonneg hp,abs_neg,abs_zero,abs_of_nonneg hr,
      add_zero,add_neg_cancel,add_comm q p,abs_of_nonneg (add_nonneg hp hq),
      abs_of_nonneg (mul_nonneg hr (add_nonneg hp hq))] at h
    exact ⟨h.1,h.2.trans (by ring)⟩

theorem minimizer (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    Candidate p q r (lower p q r) := by
  unfold lower
  obtain ⟨h₁,h₂,h₃⟩ := para_candidate hp hq hr
  rcases min_choice (S p q r) (min (2*p*(q+r)) (min (2*q*(p+r)) (2*r*(p+q)))) with h|h
  · rw [h]; exact center_candidate hp hq hr
  rw [h]
  rcases min_choice (2*p*(q+r)) (min (2*q*(p+r)) (2*r*(p+q))) with h|h
  · rw [h]; exact h₁
  rw [h]
  rcases min_choice (2*q*(p+r)) (2*r*(p+q)) with h|h
  · rw [h]; exact h₂
  · rw [h]; exact h₃

end Planar.Probes

end
end StripMinimum

/-! Two independent probes. Minkowski interpolation between a diagonal and the rectangle. -/

@[expose] public section StripRectangle
noncomputable section
open Set MeasureTheory OAI.Paper092 VolumePolynomials
open VolumePolynomials.PlanarMixedForm VolumePolynomials.PlanarCorner
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
open scoped Pointwise
namespace Planar.Probes
open Plucker

/-- Axis-parallel parallelogram with edge vectors (x,0) and (0,y). -/
def rectangle (x y : ℝ) := para (x,0) (0,y)
/-- Segment in the direction of the rectangle diagonal. -/
def diagonal (x y : ℝ) := PlanarCorner.segmentBody (x,y)

/-- Minkowski interpolation from the diagonal segment to the rectangle. -/
def between (x y t : ℝ) := (1-t) • diagonal x y + t • rectangle x y

variable {x y t a : ℝ}

theorem diagonal_widths (hx : 0 ≤ x) (hy : 0 ≤ y) :
    M (diagonal x y) U = x ∧ M (diagonal x y) V = y ∧ M (diagonal x y) (diagonal x y) = 0 := by
  simp [diagonal,U,V,M_seg_seg,determinant,abs_of_nonneg hx,abs_of_nonneg hy,mul_comm]

theorem rectangle_widths (hx : 0 ≤ x) (hy : 0 ≤ y) :
    M (rectangle x y) U = x ∧ M (rectangle x y) V = y ∧ M (rectangle x y) (rectangle x y) =
      2*x*y := by
  have h := para_values (x,0) (0,y)
  simp only [abs_of_nonneg hx,abs_of_nonneg hy,abs_zero,add_zero,zero_add,determinant,
    zero_mul,sub_zero,abs_of_nonneg (mul_nonneg hx hy)] at h
  exact ⟨h.1.1,h.1.2.1,h.2.trans (by ring)⟩

theorem rectangle_diagonal (hx : 0 ≤ x) (hy : 0 ≤ y) :
    M (rectangle x y) (diagonal x y) = 2*x*y := by
  simp only [rectangle,diagonal,para,M_add,M_seg_seg,determinant,zero_mul,sub_zero,zero_sub,
    abs_neg,mul_comm y x,abs_of_nonneg (mul_nonneg hx hy)]
  ring

theorem between_values (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : t ∈ Icc 0 1) :
    M (between x y t) U = x ∧ M (between x y t) V = y ∧
    M (between x y t) (between x y t) = 2*x*y*t*(2-t) := by
  have h (A) : M (between x y t) A =
      (1-t)*M (diagonal x y) A + t*M (rectangle x y) A := by
    rw [between,M_add,M_scale _ _ (sub_nonneg.mpr ht.2),M_scale _ _ ht.1]
  obtain ⟨hd,hd',hd''⟩ := diagonal_widths hx hy
  obtain ⟨hr,hr',hr''⟩ := rectangle_widths hx hy
  refine ⟨by rw [h,hd,hr]; ring,by rw [h,hd',hr']; ring,?_⟩
  rw [h,M_comm (diagonal x y),M_comm (rectangle x y),h,h,hd'',hr'',
    M_comm (diagonal x y) (rectangle x y),rectangle_diagonal hx hy]
  ring

theorem between_attains (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a ∈ Icc 0 (2 * x * y)) :
    ∃ t ∈ Icc (0:ℝ) 1, M (between x y t) U = x ∧ M (between x y t) V = y ∧
      M (between x y t) (between x y t) = a := by
  let f (s : ℝ) := 2*x*y*s*(2-s)
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨t,ht,hv⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc.continuousOn
    (show a ∈ Icc (f 0) (f 1) by norm_num [f]; exact ha)
  obtain ⟨hu,hw,he⟩ := between_values hx hy ht
  exact ⟨t,ht,hu,hw,he.trans hv⟩

end Planar.Probes

end
end StripRectangle

end Papers.HeineShephard
