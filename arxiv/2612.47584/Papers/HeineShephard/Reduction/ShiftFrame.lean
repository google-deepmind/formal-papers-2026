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

public import Mathlib.Algebra.Order.Field.Pointwise
public import Papers.HeineShephard.Reduction.CubicBodies
public import Papers.HeineShephard.Reduction.Normalization
public import Papers.HeineShephard.Reduction.Polar
public import Papers.HeineShephard.VolumePolynomial.BerwaldLevelSets
public import Papers.HeineShephard.VolumePolynomial.BodyNormalization
public import Papers.HeineShephard.VolumePolynomial.FirstVariableCoefficient
public import Papers.HeineShephard.VolumePolynomial.LinearFrame
public import Papers.HeineShephard.VolumePolynomial.PlanarComparison
public import Papers.HeineShephard.VolumePolynomial.SlopeAtomKernel

namespace Papers.HeineShephard

/-! Equality in the planar Brunn–Minkowski theorem, including a
cancellation form which does not require both sums to be full-dimensional. -/

@[expose] public section Rigidity
noncomputable section

open VolumePolynomials VolumePolynomials.BodySupport
open MixedVolume.SeriesSupport
open MeasureTheory
open scoped Pointwise

namespace Arithmetic

theorem polar_rigidity {K L : K2} (hK : 0 < area K)
    (h₁ : polar K K = polar L K) (h₂ : polar K L = polar L L) :
    ∃ v, L = translateBody v K := by
  rw [polar_comm L K, polar_self] at h₁
  rw [polar_self] at h₂
  have hA : area L = area K := by linarith
  have hS : area (K + L) = 4 * area K := by rw [area_plus]; linarith
  obtain ⟨v,hv⟩ := equal_area_translates K.convex K.isCompact L.convex L.isCompact
    hK hA hS
  exact ⟨v, ConvexBody.ext (by rw [coe_translateBody, hv])⟩

theorem cancel_translation {K L U : K2} {v : P2}
    (h : L + U = translateBody v (K + U)) : L = translateBody v K := by
  apply MixedVolume.SeriesSupport.ext
  intro l
  have hs := congrArg (fun B => support B l) h
  simp only [support_translate, BodySupport.support_add] at hs ⊢
  linarith

/-- A common positive-area summand rules out the exceptional parallel
segment case. Cancellation holds exactly at the level of support functions. -/
theorem polar_rigidity_anchor {K L U : K2} (hU : 0 < area U)
    (h₁ : polar K K = polar L K) (h₂ : polar K L = polar L L)
    (h₃ : polar K U = polar L U) :
    ∃ v, L = translateBody v K := by
  have h : 0 < area (K+U) := by
    rw [area_plus]
    exact add_pos_of_nonneg_of_pos (add_nonneg (area_nonneg _) (polar_nonneg _ _)) hU
  obtain ⟨v,hv⟩ := polar_rigidity (L := L+U) h
    (by simp only [polar_add_left, polar_add_right, h₁, h₃])
    (by simp only [polar_add_left, polar_add_right, h₂, h₃])
  exact ⟨v,cancel_translation hv⟩

end Arithmetic

end
end Rigidity

/-! Identification of the two planar copies, including any lower
dimensional or degenerate states, using a positive-area reference. -/

@[expose] public section Identification
noncomputable section
open VolumePolynomials

namespace Arithmetic.Diagram

variable {σ τ : Type} {D : Diagram σ τ ℝ} {B C : σ → K2} {a b : τ → ℝ}

theorem Fits.BB (h : D.Fits (place B C a b)) (i j : σ) :
    polar (B i) (B j) = D.mix i j := by
  have he := h (.B i) (.B j) .I
  simpa only [place, table, central, triple_BBr, abs_one, one_mul] using he

theorem Fits.CC (h : D.Fits (place B C a b)) (i j : σ) :
    polar (C i) (C j) = D.mix i j := by
  simpa only [place, table, central, triple_CCr] using h (.C i) (.C j) .I

theorem Fits.BC (h : D.Fits (place B C a b)) (i j : σ) :
    polar (B i) (C j) = D.mix i j := by
  simpa only [place, table, triple_BCI] using h (.B i) (.C j) .I

theorem Fits.same (h : D.Fits (place B C a b)) {r : σ} (hp : 0 < D.mix r r)
    (i : σ) : ∃ v, C i = translateBody v (B i) := by
  have h₀ : 0 < area (B r) := by
    have h' := h.BB r r
    rw [polar_self] at h'
    linarith
  apply polar_rigidity_anchor h₀
  · rw [polar_comm (C i), h.BB, h.BC]
  · rw [h.BC, h.CC]
  · rw [polar_comm (B i), polar_comm (C i), h.BB, h.BC]

theorem Fits.identify (h : D.Fits (place B C a b)) {r : σ} (hp : 0 < D.mix r r) :
    D.Fits (place B B a b) := by
  have he (i : Label σ τ) : ∃ v, place B C a b i = translateBody v (place B B a b i) := by
    cases i with
    | C i =>
      obtain ⟨x,hx⟩ := h.same hp i
      refine ⟨Holonomy.embedXY x,?_⟩
      simp only [place, Cplane, hx, mapBody_translate]
    | B i => exact ⟨0,(translateBody_zero _).symm⟩
    | S u => exact ⟨0,(translateBody_zero _).symm⟩
    | I => exact ⟨0,(translateBody_zero _).symm⟩
  exact fun i j k => (triple_of_translated he i j k).symm.trans (h i j k)

theorem Fits.height_C (h : D.Fits (place B C a b)) {r : σ} (hp : 0 < D.mix r r)
    (i : σ) : ht (C i) = D.height i := by
  have he := h (.B r) (.B r) (.C i)
  simp only [place, table, triple_BBC, h.BB] at he
  exact mul_left_cancel₀ hp.ne' he

theorem Fits.height_B (h : D.Fits (place B C a b)) {r : σ} (hp : 0 < D.mix r r)
    (i : σ) : ht (B i) = D.height i :=
  (h.identify hp).height_C hp i

theorem Fits.width_C (h : D.Fits (place B C a b)) (l : τ) (i : σ) :
    Arithmetic.breadth (C i) (detDir (-a l,1-b l)) = D.breadth l i := by
  simpa only [place, table, triple_CSI] using h (.C i) (.S l) .I

theorem Fits.cross (h : D.Fits (place B C a b)) (i : σ) (l : τ) (j : σ) :
    polar (C i) (mapBody (tilt (a l) (b l)) (B j)) = D.cross i l j := by
  simpa only [place, table, triple_BCr] using h (.B j) (.C i) (.S l)

theorem Fits.data (h : D.Fits (place B C D.label (fun _ => D.q))) {r : σ}
    (hp : 0 < D.mix r r) : D.Data B := by
  have he := h.identify hp
  exact ⟨fun i => (he.height_C hp i).symm, fun i j => (he.BB i j).symm,
    fun l i => (he.width_C l i).symm, fun i l j => (he.cross i l j).symm⟩

end Arithmetic.Diagram

end
end Identification

/-! The remaining unit-determinant coordinate freedom in the first
axis, after both planes and the central reference are fixed. -/

@[expose] public section Slide
noncomputable section
open VolumePolynomials

namespace Arithmetic

theorem adjust_ref (r s a b : ℝ) :
    adjust r s s 1 1 (refVec a b) = refVec (r*a + s*(b-1)) b := by
  ext i
  fin_cases i <;> simp [adjust_apply, refVec]
  ring

namespace Diagram

variable {σ τ : Type} {D : Diagram σ τ ℝ} {B C : σ → K2} {a b : τ → ℝ}

theorem Fits.move (h : D.Fits (place B C a b)) (r s : ℝ) (hr : |r| = 1) :
    ∃ B' C' : σ → K2, D.Fits (place B' C' (fun l => r*a l + s*(b l-1)) b) := by
  let T := adjust r s s 1 1
  have h₁ (x : P3) (hx : x 1 = 0) : T x 1 = 0 := by simp [T,adjust_apply,hx]
  have h₂ (x : P3) (hx : x 2 = 0) : T x 2 = 0 := by simp [T,adjust_apply,hx]
  obtain ⟨B',C',he⟩ := layout_map B C (fun i => refVec (a i) (b i)) (refVec 0 1) T h₁ h₂
  have he' (i : Label σ τ) : mapBody T (place B C a b i) =
      place B' C' (fun l => r*a l + s*(b l-1)) b i := by
    rw [← layout_place, ← layout_place, he]
    simp only [T,Function.comp_def,adjust_ref,sub_self,mul_zero,add_zero]
  refine ⟨B',C',?_⟩
  intro i j k
  rw [← he', ← he', ← he']
  simp only [T, triple_adjust, mul_one, hr, one_mul, h i j k]

end Diagram

end Arithmetic

end
end Slide

/-!
# The shear section of the four-body volume locus

The two reference segments force the unit shear once the common area
exceeds one half. The other possible sign would put the planar body in
a parallelogram of area one half.
-/

@[expose] public section Shear
noncomputable section

open VolumePolynomials MeasureTheory

namespace Arithmetic

theorem area_bound (K : K2) : area K ≤ breadth K xAxis * ht K := by
  have h : (K : Set P2) ⊆
      (xAxis '' (K : Set P2)) ×ˢ (yAxis '' (K : Set P2)) := by
    intro x hx
    exact ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩
  have hc := (K.isCompact.image xAxis.continuous).prod (K.isCompact.image yAxis.continuous)
  have hm := measureReal_mono (μ := volume) h hc.measure_lt_top.ne
  rw [measureReal_def, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
    ENNReal.toReal_mul] at hm
  rw [← breadth_volume,ht,← breadth_volume]
  exact hm

theorem opposite_bound (K : K2) (a : ℝ) :
    2 * area K ≤ breadth K (detDir (-a, 2)) * ht K := by
  let f := (PlanarExtrusion.frameMap (-2,0) (-a,1)).toContinuousLinearMap
  have hd : LinearMap.det f.toLinearMap = -2 := by
    change LinearMap.det (PlanarExtrusion.frameMap _ _) = _
    rw [PlanarExtrusion.frameMap_det]
    simp [PlanarExtrusion.determinant]
  have hx : xAxis.comp f = detDir (-a,2) := by
    apply ContinuousLinearMap.ext
    intro x
    simp [f,PlanarExtrusion.frameMap]
    ring
  have hy : yAxis.comp f = yAxis := by
    apply ContinuousLinearMap.ext
    intro x
    simp [f,PlanarExtrusion.frameMap]
  have h := area_bound (mapBody f K)
  rw [area_map, hd, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2), ht, breadth_map,
    breadth_map, hx, hy] at h
  exact h

namespace Shear

/-- Unit horizontal shear sending (x,y) to (x+y,y). -/
def R : P2 →L[ℝ] P2 := tilt 1 1

@[simp] theorem R_apply (x : P2) : R x = (x.1+x.2,x.2) := by simp [R]

/-- Image of the planar body under the unit shear. -/
def shear (K : K2) : K2 := mapBody R K
/-- Mixed area between a body and its shear. -/
def mixed (K : K2) : ℝ := PlanarMixedForm.mixedArea volume K (shear K)

theorem polar_eq (K : K2) : polar K (shear K) = 2 * mixed K := rfl

/-- Four variable labels for the single-state shear construction. -/
def coordinates : Fin 4 ≃ Label Unit Unit where
  toFun := ![.B (),.C (),.S (),.I]
  invFun
    | .B _ => 0
    | .C _ => 1
    | .S _ => 2
    | .I => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by cases i <;> rfl

/-- Single-state diagram with area A and mixed area V against its shear. -/
def diagram (A V : ℝ) : Diagram Unit Unit ℝ where
  q := 1
  label _ := 1
  height _ := 1
  mix _ _ := 2*A
  breadth _ _ := 1
  cross _ _ _ := 2*V

/-- Four-variable cubic coefficient array of the shear diagram. -/
def H (A V : ℝ) : Coefficients 4 3 := cubic coordinates (diagram A V).table

theorem H_squarefree (A V : ℝ) : SquarefreeAt 3 (H A V) :=
  Diagram.squarefree (D := diagram A V) (fun _ _ => rfl) coordinates

theorem data_iff (A V : ℝ) (K : K2) :
    (diagram A V).Data (fun _ => K) ↔ ht K = 1 ∧ area K = A ∧ mixed K = V := by
  constructor
  · intro h
    have ha : 2*A = polar K K := h.m () ()
    have hv : 2*V = polar K (shear K) := h.x () () ()
    rw [polar_self] at ha
    rw [polar_eq] at hv
    exact ⟨(h.h ()).symm,by linarith,by linarith⟩
  · rintro ⟨hh,ha,hv⟩
    refine ⟨fun _ => hh.symm,?_,?_,?_⟩
    · intro i j
      change 2*A = polar K K
      rw [polar_self,ha]
    · intro i j
      change 1 = breadth K (detDir (-1,1-1))
      rw [sub_self,detDir_horizontal,hh]
      norm_num
    · intro i a j
      change 2*V = polar K (shear K)
      rw [polar_eq,hv]

theorem orientation {A V : ℝ} (hA : 1 / 2 < A)
    {B C : Unit → K2} {a b : Unit → ℝ}
    (hf : (diagram A V).Fits (place B C a b)) (hb : ∀ i, |b i| = 1) :
    b = (fun _ => 1) ∧ |a ()| = 1 := by
  have hp : 0 < (diagram A V).mix () () := by change 0 < 2*A; linarith
  have hh : ht (C ()) = 1 := hf.height_C hp ()
  have hw : breadth (C ()) (detDir (-a (),1-b ())) = 1 := hf.width_C () ()
  rcases (abs_eq (zero_le_one : (0:ℝ) ≤ 1)).mp (hb ()) with h|h
  · rw [h,sub_self,detDir_horizontal,abs_neg,hh,mul_one] at hw
    exact ⟨by funext i; exact h, hw⟩
  · have ha : polar (C ()) (C ()) = 2*A := hf.CC () ()
    rw [polar_self] at ha
    rw [h,show (1:ℝ)- -1 = 2 by norm_num] at hw
    have ht := opposite_bound (C ()) (a ())
    rw [hw,hh] at ht
    linarith

/-- Shear section for area above one half, with area, vertical width, and mixed area
against the linear image under (x,y) ↦ (x+y,y). -/
theorem section_iff {A V : ℝ} (hA : 1 / 2 < A) :
    H A V ∈ VolumeLocus 4 3 ↔
      ∃ K : K2, ht K = 1 ∧ area K = A ∧ mixed K = V := by
  constructor
  · intro h
    have hp : 0 < (diagram A V).mix () () := by change 0 < 2*A; linarith
    obtain ⟨B,C,a,b,hf,hb⟩ := Diagram.normalized (D := diagram A V) coordinates
      (fun _ _ => rfl) hp zero_lt_one h
    obtain ⟨rfl,ha⟩ := orientation hA hf hb
    obtain ⟨B',C',h'⟩ := hf.move (a ()) 0 ha
    have eq : (fun i => a () * a i + 0 * ((1:ℝ)-1)) = fun _ => (1:ℝ) := by
      funext i
      cases i
      have hx := congrArg (fun x : ℝ => x^2) ha
      simpa [sq_abs, ← pow_two] using hx
    rw [eq] at h'
    exact ⟨B' (), (data_iff A V _).mp (h'.data hp)⟩
  · rintro ⟨K,hK⟩
    exact Diagram.data_locus coordinates (D := diagram A V) le_rfl ((data_iff A V K).mpr hK)

end Shear

end Arithmetic

end
end Shear

/-!
# Volume of two bodies in transverse planes meeting in a line

Adapted from Caius Folkerts' `VolumePolynomials/CrossPlaneVolume.lean`
(see `volume_polynomials/assembly_part01.lean`). The two transverse
directions may now be arbitrary finite-dimensional spaces.
-/

@[expose] public section Cross
noncomputable section
open Set MeasureTheory VolumePolynomials VolumePolynomials.PlanarExtrusion
open scoped Pointwise ENNReal

namespace Arithmetic.Cross

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Embed the first factor by adjoining zero in the second transverse space. -/
def firstPlane (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] : (ℝ × E) →L[ℝ] ℝ ×
    (E × G) where
  toFun p := (p.1, (p.2, 0))
  map_add' p q := by ext <;> simp
  map_smul' r p := by ext <;> simp
  cont := by fun_prop

/-- Embed the second factor by adjoining zero in the first transverse space. -/
def secondPlane (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] : (ℝ × F) →L[ℝ] ℝ ×
    (G × F) where
  toFun p := (p.1, (0, p.2))
  map_add' p q := by ext <;> simp
  map_smul' r p := by ext <;> simp
  cont := by fun_prop

/-- Minkowski sum of the two embedded sets with their shared real coordinate. -/
def planeSum (A : Set (ℝ × E)) (B : Set (ℝ × F)) : Set (ℝ × (E × F)) := firstPlane F '' A +
    secondPlane E '' B

theorem planeSum_compact {A : Set (ℝ × E)} {B : Set (ℝ × F)} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (planeSum A B) :=
  (hA.image (firstPlane F).continuous).add (hB.image (secondPlane E).continuous)

theorem fiber_planeSum (A : Set (ℝ × E)) (B : Set (ℝ × F)) (y : E) (z : F) :
    fiber (planeSum A B) (y, z) = fiber A y + fiber B z := by
  first
  | ext x
    constructor
    · rintro ⟨a, ⟨⟨u, v⟩, huv, rfl⟩, b, ⟨⟨r, s⟩, hrs, rfl⟩, heq⟩
      have hv : v = y := by
        first
        | simpa [firstPlane, secondPlane] using
            (congrArg (fun p : (ℝ × (E × F)) => p.2.1) heq)
      have hs : s = z := by
        first
        | simpa [firstPlane, secondPlane] using
            (congrArg (fun p : (ℝ × (E × F)) => p.2.2) heq)
      subst v
      subst s
      exact ⟨u, huv, r, hrs, by
        simpa [firstPlane, secondPlane] using congrArg Prod.fst heq⟩
    · rintro ⟨u, hu, v, hv, huv⟩
      refine ⟨firstPlane F (u, y), ⟨(u, y), hu, rfl⟩,
        secondPlane E (v, z), ⟨(v, z), hv, rfl⟩, ?_⟩
      ext <;> simp [firstPlane, secondPlane, huv]

theorem fiber_measure_planeSum {A : Set (ℝ × E)} {B : Set (ℝ × F)}
    (hA : IsCompact A) (hB : IsCompact B) (hcA : Convex ℝ A) (hcB : Convex ℝ B)
    (y : E) (z : F) :
    volume (fiber (planeSum A B) (y, z)) =
      volume (fiber A y) * (projection B).indicator (fun _ => (1 : ℝ≥0∞)) z +
      (projection A).indicator (fun _ => (1 : ℝ≥0∞)) y * volume (fiber B z) := by
  first
  | classical
    rw [fiber_planeSum]
    by_cases hy : y ∈ projection A
    · by_cases hz : z ∈ projection B
      · simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hz, mul_one, one_mul]
        exact CrossPlaneVolume.length_add_nonempty_intervals (fiber_compact hA y)
          (fiber_compact hB z)
          (fiber_convex hcA y) (fiber_convex hcB z)
          ((fiber_nonempty_iff A y).mpr hy) ((fiber_nonempty_iff B z).mpr hz)
      · have hempty : fiber B z = ∅ := Set.not_nonempty_iff_eq_empty.mp
          (fun h => hz ((fiber_nonempty_iff B z).mp h))
        simp [hempty, Set.indicator_of_notMem hz]
    · have hempty : fiber A y = ∅ := Set.not_nonempty_iff_eq_empty.mp
        (fun h => hy ((fiber_nonempty_iff A y).mp h))
      simp [hempty, Set.indicator_of_notMem hy]

variable [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
  [IsLocallyFiniteMeasure (volume : Measure E)] [MeasureSpace F] [BorelSpace F]
  [SecondCountableTopology F] [IsLocallyFiniteMeasure (volume : Measure F)]

/-- The exact product-volume identity, including empty and degenerate sets. -/
theorem volume_planeSum {A : Set (ℝ × E)} {B : Set (ℝ × F)}
    (hA : IsCompact A) (hB : IsCompact B) (hcA : Convex ℝ A) (hcB : Convex ℝ B) :
    volume (planeSum A B) =
      volume A * volume (projection B) + volume (projection A) * volume B := by
  first
  | have ha : Measurable (fun y => volume (fiber A y)) :=
      measurable_measure_prodMk_right hA.measurableSet
    have hb : Measurable (fun z => volume (fiber B z)) :=
      measurable_measure_prodMk_right hB.measurableSet
    have hpA : IsCompact (projection A) := hA.image continuous_snd
    have hpB : IsCompact (projection B) := hB.image continuous_snd
    have hia : Measurable ((projection A).indicator (fun _ => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hpA.measurableSet
    have hib : Measurable ((projection B).indicator (fun _ => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hpB.measurableSet
    have hvolA : (∫⁻ y : E, volume (fiber A y)) = volume A :=
      (Measure.prod_apply_symm hA.measurableSet).symm
    have hvolB : (∫⁻ z : F, volume (fiber B z)) = volume B :=
      (Measure.prod_apply_symm hB.measurableSet).symm
    calc
      volume (planeSum A B) = ∫⁻ p : E × F, volume (fiber (planeSum A B) p) :=
        Measure.prod_apply_symm (planeSum_compact hA hB).measurableSet
      _ = ∫⁻ p : E × F,
          volume (fiber A p.1) * (projection B).indicator (fun _ => (1 : ℝ≥0∞)) p.2 +
          (projection A).indicator (fun _ => (1 : ℝ≥0∞)) p.1 * volume (fiber B p.2) :=
        lintegral_congr (fun p => fiber_measure_planeSum hA hB hcA hcB p.1 p.2)
      _ = (∫⁻ p : E × F,
          volume (fiber A p.1) * (projection B).indicator (fun _ => (1 : ℝ≥0∞)) p.2) +
          ∫⁻ p : E × F,
          (projection A).indicator (fun _ => (1 : ℝ≥0∞)) p.1 * volume (fiber B p.2) :=
        lintegral_add_left ((ha.comp measurable_fst).mul (hib.comp measurable_snd)) _
      _ = (∫⁻ y, volume (fiber A y)) *
          (∫⁻ z, (projection B).indicator (fun _ => (1 : ℝ≥0∞)) z) +
          (∫⁻ y, (projection A).indicator (fun _ => (1 : ℝ≥0∞)) y) *
          ∫⁻ z, volume (fiber B z) := by
        rw [Measure.volume_eq_prod, lintegral_prod_mul ha.aemeasurable hib.aemeasurable,
          lintegral_prod_mul hia.aemeasurable hb.aemeasurable]
      _ = volume A * volume (projection B) + volume (projection A) * volume B := by
        rw [hvolA, hvolB,
          lintegral_indicator_const hpA.measurableSet,
          lintegral_indicator_const hpB.measurableSet, one_mul, one_mul]

theorem realVolume_planeSum {A : Set (ℝ × E)} {B : Set (ℝ × F)}
    (hA : IsCompact A) (hB : IsCompact B) (hcA : Convex ℝ A) (hcB : Convex ℝ B) :
    volume.real (planeSum A B) =
      volume.real A * volume.real (projection B) + volume.real (projection A) * volume.real B := by
  first
  | have hpA : IsCompact (projection A) := hA.image continuous_snd
    have hpB : IsCompact (projection B) := hB.image continuous_snd
    have h := congrArg ENNReal.toReal (volume_planeSum hA hB hcA hcB)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top hA.measure_ne_top hpB.measure_ne_top)
        (ENNReal.mul_ne_top hpA.measure_ne_top hB.measure_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at h
    exact h

end Arithmetic.Cross

end
end Cross

/-!
# Collapsing a reference body to a single segment

The stretch is allowed to be singular. No positivity assumption on the
intrinsic measure of either body or its projection is needed.
-/

@[expose] public section Collapse
noncomputable section

open MeasureTheory VolumePolynomials VolumePolynomials.PlanarExtrusion Set
open scoped Pointwise ENNReal

namespace Arithmetic.Cross

variable {d k : ℕ}

/-- Scale only the shared real coordinate by the factor b. -/
def stretch (b : ℝ) : (ℝ × Space d) →L[ℝ] (ℝ × Space d) where
  toFun p := (b * p.1, p.2)
  map_add' p q := by ext <;> simp [mul_add]
  map_smul' r p := by ext <;> simp [mul_left_comm]
  cont := by fun_prop

theorem fiber_stretch (b : ℝ) (C : Set (ℝ × Space d)) (y : Space d) :
    fiber (stretch b '' C) y = b • fiber C y := by
  ext x
  constructor
  · rintro ⟨⟨u, v⟩, huv, he⟩
    have hv : v = y := congrArg Prod.snd he
    subst v
    exact ⟨u, huv, congrArg Prod.fst he⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(u, y), hu, rfl⟩

theorem projection_stretch (b : ℝ) (C : Set (ℝ × Space d)) :
    projection (stretch b '' C) = projection C := by
  rw [projection, image_image]
  rfl

theorem volume_stretch (C : Set (ℝ × Space d)) (hC : IsCompact C)
    {b : ℝ} (hb : 0 ≤ b) :
    volume.real (stretch b '' C) = b * volume.real C := by
  have h : volume (stretch b '' C) = ENNReal.ofReal b * volume C := by
    calc
      volume (stretch b '' C) = ∫⁻ y, volume (fiber (stretch b '' C) y) :=
        Measure.prod_apply_symm (hC.image (stretch b).continuous).measurableSet
      _ = ∫⁻ y, ENNReal.ofReal b * volume (fiber C y) := by
        apply lintegral_congr
        intro y
        rw [fiber_stretch, Measure.addHaar_smul_of_nonneg volume hb,
          Module.finrank_self, pow_one]
      _ = ENNReal.ofReal b * volume C := by
        have hm : Measurable (fun y => volume (fiber C y)) :=
          measurable_measure_prodMk_right hC.measurableSet
        rw [lintegral_const_mul _ hm]
        congr 1
        exact (Measure.prod_apply_symm hC.measurableSet).symm
  rw [measureReal_def, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb]
  rfl

/-- Horizontal segment of length a with all transverse coordinates zero. -/
def extrusion (a : ℝ) (ha : 0 ≤ a) : ConvexBody (ℝ × Space d) where
  carrier := horizontal a
  convex' := (convex_Icc 0 a).prod (convex_singleton (0 : Space d))
  isCompact' := horizontal_compact _
  nonempty' := ⟨(0,0), ⟨le_rfl, ha⟩, rfl⟩

theorem smul_extrusion {a z : ℝ} (ha : 0 ≤ a) (hz : 0 < z) :
    ((z • extrusion (d := d) a ha : ConvexBody (ℝ × Space d)) : Set (ℝ × Space d)) =
      horizontal (z * a) := by
  have hI : z • Icc (0 : ℝ) a = Icc 0 (z*a) := by
    rw [LinearOrderedField.smul_Icc hz, mul_zero]
  change z • (Icc 0 a ×ˢ {(0 : Space d)}) = Icc 0 (z*a) ×ˢ {0}
  rw [← hI]
  ext p
  constructor
  · rintro ⟨⟨x,y⟩, ⟨hx, hy⟩, rfl⟩
    change y = 0 at hy
    subst y
    exact ⟨⟨x, hx, rfl⟩, smul_zero _⟩
  · rcases p with ⟨u,v⟩
    rintro ⟨⟨x,hx,hxu⟩, hv⟩
    change z • x = u at hxu
    change v = 0 at hv
    subst u v
    exact ⟨(x,0), ⟨hx, rfl⟩, Prod.ext rfl (smul_zero _)⟩

/-- Replace the body by a horizontal segment whose length equals its volume. -/
def collapse (K : ConvexBody (ℝ × Space k)) : ConvexBody (ℝ × Space d) :=
  extrusion (volume.real (K : Set (ℝ × Space k))) measureReal_nonneg

/-- Horizontal scaling by the volume of the transverse projection. -/
def stretchOf (K : ConvexBody (ℝ × Space k)) : (ℝ × Space d) →L[ℝ] (ℝ × Space d) :=
  stretch (volume.real (projection (K : Set (ℝ × Space k))))

theorem projection_smul (z : ℝ) (C : Set (ℝ × Space k)) :
    projection (z • C) = z • projection C := by
  exact Set.image_smul_comm Prod.snd z C (fun _ => rfl)

/-- The volume identity used for stabilization, with the determinant of the change
of coordinates kept separate. -/
theorem collapse_formula (K : ConvexBody (ℝ × Space k))
    (L : ConvexBody (ℝ × Space d)) {z : ℝ} (hz : 0 < z) :
    volume.real (planeSum (L : Set (ℝ × Space d)) (z • (K : Set (ℝ × Space k)))) =
      z ^ k * volume.real ((mapBody (stretchOf K) L + z • collapse K :
        ConvexBody (ℝ × Space d)) : Set (ℝ × Space d)) := by
  have h1 : volume.real (z • (K : Set (ℝ × Space k))) =
      z ^ (k+1) * volume.real (K : Set (ℝ × Space k)) := by
    simp only [measureReal_def, Measure.addHaar_smul_of_nonneg volume hz.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hz.le _)]
    simp [Space, add_comm]
  have h2 : volume.real (z • projection (K : Set (ℝ × Space k))) =
      z ^ k * volume.real (projection (K : Set (ℝ × Space k))) := by
    simp only [measureReal_def, Measure.addHaar_smul_of_nonneg volume hz.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hz.le _)]
    simp [Space]
  rw [realVolume_planeSum L.isCompact (K.isCompact.smul z) L.convex (K.convex.smul z),
    projection_smul, h1, h2, ConvexBody.coe_add, collapse, smul_extrusion _ hz,
    realVolume_add_horizontal (mapBody (stretchOf K) L).isCompact
      (mapBody (stretchOf K) L).convex (mul_nonneg hz.le measureReal_nonneg),
    stretchOf, coe_mapBody, projection_stretch, volume_stretch _ L.isCompact measureReal_nonneg]
  ring

end Arithmetic.Cross

end
end Collapse

/-! Coordinates for a realization with a prescribed range of exponents. -/

@[expose] public section ShiftFrame
noncomputable section
open Module MeasureTheory Set VolumePolynomials
open scoped BigOperators Pointwise

namespace Arithmetic

variable {n d k : ℕ}

/-- Erase the distinguished summand by replacing it with a point. -/
def rest (K : Fin n → Body d) (i : Fin n) : Fin n → Body d :=
  fun j => if j = i then 0 else K j

theorem rest_centered {K : Fin n → Body d} (hK : ∀ j, (0 : Space d) ∈ K j)
    (i j : Fin n) : (0 : Space d) ∈ rest K i j := by
  unfold rest
  split
  · exact rfl
  · exact hK j

theorem rest_sum (K : Fin n → Body d) (i : Fin n) :
    ∑ j, rest K i j = partialBodySum K ({i}ᶜ : Finset (Fin n)) := by
  rw [partialBodySum, ← Fintype.sum_ite_mem ({i}ᶜ : Finset (Fin n)) K]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i <;> simp [rest, hj]

theorem mix_rest (K : Fin n → Body d) (i : Fin n) (t : Fin n → ℝ) :
    mix K t = mix (rest K i) t + t i • K i := by
  rw [← mix_add_single]
  congr 1
  funext j
  by_cases h : j = i <;> simp [rest, h]

theorem mix_mem_linearHull_sum {K : Fin n → Body d} (hK : ∀ j, (0 : Space d) ∈ K j)
    (t : Fin n → ℝ) {x : Space d} (hx : x ∈ mix K t) :
    x ∈ linearHull (∑ j, K j) := by
  obtain ⟨p, hp, rfl⟩ := (mem_sum_body (fun j => t j • K j) x).mp hx
  apply Submodule.sum_mem
  intro j _
  have hj : p j ∈ t j • (K j : Set (Space d)) := hp j
  obtain ⟨u, hu, he⟩ := hj
  rw [← he]
  exact Submodule.smul_mem _ _ (mem_linearHull (body_le_sum_of_zero_mem K hK j hu))

/-- A linear frame suffices for every realization of a nonzero stabilized
array after translating each body to contain zero. -/
theorem shifted_frame {K : Fin n → Body (d + 1 + k)}
    {c : Coefficients n (d + 1)} {i : Fin n} (hi : SquarefreeAt i c)
    (hK : Realizes K (shifted i k c))
    (h0 : ∀ j, (0 : Space (d + 1 + k)) ∈ K j)
    (hfull : 0 < bodyVolume (∑ j, K j)) :
    ∃ T : Space (d+1+k) ≃L[ℝ] (ℝ × Space d × Space k),
      (∀ t : Fin n → ℝ, ∀ x ∈ mix (rest K i) t, (T x).2.2 = 0) ∧
      (∀ x ∈ K i, (T x).2.1 = 0) := by
  let W := linearHull (∑ j, rest K i j)
  let H := linearHull (K i)
  have hW0 := zero_mem_sum_body (rest K i) (rest_centered h0 i)
  have hH : finrank ℝ H ≤ k + 1 := by
    obtain ⟨β, hp, he, _⟩ := degree_dimension hK hfull {i}
    obtain ⟨α, rfl, ha⟩ := shifted_support i k c hp.ne'
    simp only [partialExponent, partialBodySum, Finset.sum_singleton,
      HigherLift.affineDimension_eq_linearHull _ (h0 i), shift_apply, ite_true] at he
    dsimp only [H]
    have h := hi α ha
    omega
  have hW : finrank ℝ W ≤ d + 1 := by
    obtain ⟨β, hp, he, _⟩ := degree_dimension hK hfull ({i}ᶜ : Finset (Fin n))
    obtain ⟨α, rfl, _⟩ := shifted_support i k c hp.ne'
    have he' := Finset.sum_add_sum_compl ({i} : Finset (Fin n))
      (fun j => ((shift i k α).val j : ℕ))
    rw [(shift i k α).property, Finset.sum_singleton, shift_apply, ite_eq_left rfl] at he'
    rw [← rest_sum, HigherLift.affineDimension_eq_linearHull _ hW0] at he
    dsimp only [W]
    unfold partialExponent at he
    omega
  have ht : H ⊔ W = ⊤ := by
    have h := (bodyVolume_pos_iff_linearHull_eq_top (zero_mem_sum_body K h0)).mp hfull
    rw [← partialBodySum_add_compl K {i}, ← rest_sum,
      show partialBodySum K {i} = K i by simp [partialBodySum],
      linearHull_add (h0 i) hW0] at h
    exact h
  obtain ⟨T, hT, hU⟩ := common_frame (by simp [Space]) W H hW hH ht
  exact ⟨T, fun t x hx => hT x (mix_mem_linearHull_sum (rest_centered h0 i) t hx),
    fun x hx => hU x (mem_linearHull hx)⟩

end Arithmetic

end
end ShiftFrame

end Papers.HeineShephard
