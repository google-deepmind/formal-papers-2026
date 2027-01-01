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

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Papers.HeineShephard.Reduction.EdgeEnergy
public import Papers.HeineShephard.Reduction.ShiftFrame
public import Papers.HeineShephard.Sections.Chord
public import Papers.HeineShephard.VolumePolynomial.BerwaldLevelSets

namespace Papers.HeineShephard

/-! # Supporting lines determine the two derivative laws -/

@[expose] public section Laws
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace Sections

open Papers.HeineShephard.Arithmetic VolumePolynomials VolumePolynomials.BodySupport
open scoped Pointwise

/-- Linear form sending (x,y) to sy−x. -/
def direction (s : ℝ) : L2 := s • yAxis - xAxis

@[simp] theorem direction_apply (s : ℝ) (p : P2) : direction s p = s*p.2 - p.1 := rfl

/-- Support in the shear direction after removing the bottom-height contribution. -/
def profile (K : K2) (s : ℝ) := support K (direction s) - s * bottom K

variable {K L : K2}

theorem profile_max (K : K2) (s : ℝ) :
    ∃ x ∈ Icc 0 (ht K), profile K s = s*x - lower K x ∧
      ∀ y ∈ Icc 0 (ht K), s*y - lower K y ≤ profile K s := by
  have hb (y : ℝ) (hy : y ∈ Icc 0 (ht K)) : s*y - lower K y ≤ profile K s := by
    have hp := le_support K (direction s) (lower_mem hy)
    rw [direction_apply] at hp
    dsimp only at hp
    rw [profile]
    linarith
  obtain ⟨p,hp,he⟩ := exists_support K (direction s)
  refine ⟨p.2 - bottom K,height_mem hp,le_antisymm ?_ (hb _ (height_mem hp)),hb⟩
  have hm : (p.1,bottom K + (p.2 - bottom K)) ∈ K := by simpa using hp
  rw [profile,← he,direction_apply]
  linarith [lower_le hm]

theorem left_tracks (hK : 0 < ht K) : Tracks (leftLaw K) (profile K) :=
  (lower_curve hK).tracks (profile_max K)

theorem right_tracks (hK : 0 < ht K) : Tracks (rightLaw K) (profile (turn K)) := by
  rw [right_eq_left_turn]
  exact left_tracks (by rw [turn_ht]; exact hK)

theorem bottom_add (K L : K2) : bottom (K+L) = bottom K + bottom L := by
  simp only [bottom,BodySupport.support_add]
  ring

theorem height_add (K L : K2) : ht (K+L) = ht K + ht L := breadth_add _ _ _

theorem profile_add (K L : K2) (s : ℝ) : profile (K+L) s = profile K s + profile L s := by
  simp only [profile,BodySupport.support_add,bottom_add]
  ring

theorem turn_add (K L : K2) : turn (K+L) = turn K + turn L := mapBody_add _ _ _

/-- The lower endpoint slope laws merge under Minkowski addition. -/
theorem left_add (hK : 0 < ht K) (hL : 0 < ht L) : leftLaw (K+L) = leftLaw K + leftLaw L := by
  have hp : 0 < ht (K+L) := by rw [height_add]; exact add_pos hK hL
  apply (left_tracks hp).unique
  exact ((left_tracks hK).add (left_tracks hL)).congr (by intro s t; rw [profile_add,profile_add])

/-- Likewise for the upper endpoint. -/
theorem right_add (hK : 0 < ht K) (hL : 0 < ht L) :
    rightLaw (K+L) = rightLaw K + rightLaw L := by
  rw [right_eq_left_turn,right_eq_left_turn,right_eq_left_turn,turn_add]
  exact left_add (by rwa [turn_ht]) (by rwa [turn_ht])

end Sections

end
end Laws

/-! # Horizontal faces of Minkowski sums -/

@[expose] public section Faces
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace Sections

open Papers.HeineShephard.Arithmetic VolumePolynomials VolumePolynomials.BodySupport
open scoped Pointwise

variable {K L : K2} {t u : ℝ}

theorem extreme_add (h : (t = 0 ∧ u = 0) ∨ (t = ht K ∧ u = ht L)) :
    level (K+L) (t+u) = level K t + level L u := by
  ext x
  change (x,bottom (K+L) + (t+u)) ∈ ((K+L : K2) : Set P2) ↔ _
  rw [bottom_add,ConvexBody.coe_add,Set.mem_add,Set.mem_add]
  constructor
  · rintro ⟨⟨a,b⟩,ha,⟨c,d⟩,hc,he⟩
    have he₁ : a+c=x := congrArg Prod.fst he
    have he₂ : b+d=bottom K + bottom L + (t+u) := congrArg Prod.snd he
    have hb : b - bottom K ∈ Icc 0 (ht K) := height_mem ha
    have hd : d - bottom L ∈ Icc 0 (ht L) := height_mem hc
    have hm : b = bottom K + t ∧ d = bottom L + u := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;>
        linarith [hb.1,hb.2,hd.1,hd.2]
    rw [hm.1] at ha
    rw [hm.2] at hc
    exact ⟨a,ha,c,hc,he₁⟩
  · rintro ⟨a,ha,c,hc,rfl⟩
    refine ⟨(a,bottom K+t),ha,(c,bottom L+u),hc,?_⟩
    ext
    · rfl
    · simp only [Prod.snd_add]
      ring

theorem bounds {K : K2} {t : ℝ} (h : t ∈ Icc 0 (ht K)) : lower K t ≤ upper K t :=
  lower_le (upper_mem h)

theorem extreme_length (h : (t = 0 ∧ u = 0) ∨ (t = ht K ∧ u = ht L)) :
    volume.real (level (K+L) (t+u)) = volume.real (level K t) + volume.real (level L u) := by
  obtain ⟨ht',hu⟩ : t ∈ Icc 0 (ht K) ∧ u ∈ Icc 0 (ht L) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ht_nonneg]
  rw [extreme_add h,level_length ht',level_length hu,level_eq ht',level_eq hu,
    Icc_add_Icc (bounds ht') (bounds hu),Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr (add_le_add (bounds ht') (bounds hu)))]
  ring

theorem faceLength_add (K L : K2) : faceLength (K+L) = faceLength K + faceLength L := by
  have h₁ := extreme_length (K := K) (L := L) (Or.inl ⟨rfl,rfl⟩)
  rw [zero_add] at h₁
  have h₂ := extreme_length (K := K) (L := L) (Or.inr ⟨rfl,rfl⟩)
  rw [faceLength,faceLength,faceLength,height_add,h₁,h₂]
  ring

end Sections

end
end Faces

/-! # The two slope energies and translation by one -/

@[expose] public section Energy
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace Sections

open Papers.HeineShephard.Arithmetic.Shear

/-- Integral of the tent kernel against two copies of a slope measure. -/
def T (μ : Measure ℝ) := ∫ z : ℝ × ℝ, tent (z.1-z.2) ∂μ.prod μ

variable {μ ν ξ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ]

/-- Integral of absolute slope differences between two slope measures. -/
def paired (μ ν : Measure ℝ) := ∫ z : ℝ × ℝ, |z.1-z.2| ∂μ.prod ν

theorem diff_integrable (hμ : Integrable (fun x => x) μ) (hν : Integrable (fun x => x) ν) :
    Integrable (fun z => |z.1-z.2|) (μ.prod ν) :=
  ((hμ.comp_fst ν).sub (hν.comp_snd μ)).abs

theorem plus_integrable (hμ : Integrable (fun x => x) μ) (a : ℝ) :
    Integrable (fun x => x) (shift μ a) :=
  (integrable_map_measure (by fun_prop) (show Measurable (fun x =>
    x+a) by fun_prop).aemeasurable).mpr
    (hμ.add (integrable_const _))

theorem shift_zero (μ : Measure ℝ) : shift μ 0 = μ := by
  simp [shift]

theorem paired_add_left (hμ : Integrable (fun x => x) μ) (hν : Integrable (fun x => x) ν)
    (hξ : Integrable (fun x => x) ξ) :
    paired (μ+ν) ξ = paired μ ξ + paired ν ξ := by
  rw [paired,Measure.add_prod,integral_add_measure (diff_integrable hμ hξ)
    (diff_integrable hν hξ)]
  rfl

theorem paired_add_right (hμ : Integrable (fun x => x) μ) (hν : Integrable (fun x => x) ν)
    (hξ : Integrable (fun x => x) ξ) :
    paired μ (ν+ξ) = paired μ ν + paired μ ξ := by
  rw [paired,Measure.prod_add,integral_add_measure (diff_integrable hμ hν)
    (diff_integrable hμ hξ)]
  rfl

theorem paired_shift (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) :
    paired (shift μ a) (shift μ b) = ∫ z, |z.1-z.2+(a-b)| ∂μ.prod μ := by
  have ha : Measurable (fun x => x+a) := by fun_prop
  have hb : Measurable (fun x => x+b) := by fun_prop
  rw [paired,shift,shift,Measure.map_prod_map _ _ ha hb,
    integral_map (ha.prodMap hb).aemeasurable (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change |z.1+a - (z.2+b)| = |z.1-z.2+(a-b)|
  congr 1
  ring

/-- Polarization against a unit translate of the slope distribution. -/
theorem E_shift (hμ : Integrable (fun x => x) μ) :
    E (μ + shift μ 1) = 4 * E μ + 2 * T μ := by
  have hd : Integrable (fun z => z.1-z.2) (μ.prod μ) := (hμ.comp_fst μ).sub (hμ.comp_snd μ)
  have hp : Integrable (fun z => |z.1-z.2+1|) (μ.prod μ) := (hd.add (integrable_const _)).abs
  have hm : Integrable (fun z => |z.1-z.2-1|) (μ.prod μ) := (hd.sub (integrable_const _)).abs
  have h₁ := paired_shift μ 1 0
  have h₂ := paired_shift μ 0 1
  have h₃ := paired_shift μ 1 1
  simp only [shift_zero,sub_zero,zero_sub,← sub_eq_add_neg,sub_self,add_zero] at h₁ h₂ h₃
  have ht : T μ = (paired (shift μ 1) μ + paired μ (shift μ 1)) / 2 - E μ := by
    rw [h₁,h₂,T,E]
    simp_rw [tent_eq]
    have hh : Integrable (fun z => |z.1-z.2+1| + |z.1-z.2-1|) (μ.prod μ) := hp.add hm
    rw [integral_sub (hh.div_const 2) hd.abs,integral_div,integral_add hp hm]
  have hi := plus_integrable hμ 1
  change paired (μ + shift μ 1) (μ + shift μ 1) = _
  rw [paired_add_left hμ hi (integrable_add_measure.mpr ⟨hμ,hi⟩),paired_add_right hμ hμ hi,
    paired_add_right hi hμ hi,h₃,ht]
  change E μ + _ + (_ + E μ) = _
  ring

end Sections

end
end Energy

/-! # The unit shear and polarization -/

@[expose] public section Shear
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace Sections

open Papers.HeineShephard.Arithmetic VolumePolynomials VolumePolynomials.BodySupport
open scoped Pointwise

open Papers.HeineShephard.Arithmetic.Shear

theorem area_shear (K : K2) : area (shear K) = area K := by
  rw [shear,R,area_map,tilt_det,abs_one,one_mul]

theorem height_shear (K : K2) : ht (shear K) = ht K := by
  have he : yAxis.comp R = yAxis := by
    apply ContinuousLinearMap.ext
    intro p
    simp
  rw [ht,shear,breadth_map,he]
  rfl

theorem bottom_shear (K : K2) : bottom (shear K) = bottom K := by
  have he : (-yAxis).comp R = -yAxis := by
    apply ContinuousLinearMap.ext
    intro p
    simp
  rw [bottom,shear,MixedVolume.SeriesSupport.support_map,he]
  rfl

theorem turn_shear (K : K2) : turn (shear K) = shear (turn K) := by
  unfold turn shear
  rw [mapBody_comp,mapBody_comp]
  congr 1
  apply ContinuousLinearMap.ext
  intro p
  simp

theorem level_shear (K : K2) (t : ℝ) :
    level (shear K) t = (fun x => x+(bottom K+t)) '' level K t := by
  ext x
  change (x,bottom (shear K)+t) ∈ (shear K : Set P2) ↔ _
  rw [bottom_shear,shear,coe_mapBody]
  constructor
  · rintro ⟨⟨a,b⟩,hp,he⟩
    rw [R_apply] at he
    have ha : a+b=x := congrArg Prod.fst he
    have hb : b=bottom K+t := congrArg Prod.snd he
    subst b
    exact ⟨a,hp,ha⟩
  · rintro ⟨a,hp,rfl⟩
    exact ⟨(a,bottom K+t),hp,by rw [R_apply]⟩

theorem level_length_shear {K : K2} {t : ℝ} (ht' : t ∈ Icc 0 (ht K)) :
    volume.real (level (shear K) t) = volume.real (level K t) := by
  rw [level_shear,level_eq ht',image_add_const_Icc,
    Real.volume_real_Icc,Real.volume_real_Icc,add_sub_add_right_eq_sub]

theorem faceLength_shear (K : K2) : faceLength (shear K) = faceLength K := by
  rw [faceLength,faceLength,height_shear,level_length_shear (left_mem_Icc.mpr (ht_nonneg K)),
    level_length_shear (right_mem_Icc.mpr (ht_nonneg K))]

theorem profile_shear (K : K2) (s : ℝ) :
    profile (shear K) s = profile K (s-1) - bottom K := by
  have he : (direction s).comp R = direction (s-1) := by
    apply ContinuousLinearMap.ext
    intro p
    simp
    ring
  rw [profile,profile,bottom_shear,shear,MixedVolume.SeriesSupport.support_map,he]
  ring

variable {K : K2}

theorem left_shear (hK : 0 < ht K) : leftLaw (shear K) = shift (leftLaw K) 1 := by
  have hp : 0 < ht (shear K) := by rwa [height_shear]
  apply (left_tracks hp).unique
  apply ((left_tracks hK).shifted 1).congr
  intro s t
  rw [profile_shear,profile_shear]
  ring

theorem right_shear (hK : 0 < ht K) : rightLaw (shear K) = shift (rightLaw K) 1 := by
  rw [right_eq_left_turn,turn_shear,right_eq_left_turn]
  exact left_shear (by rwa [turn_ht])

/-- Polarizing the section area formula with the unit shear. -/
theorem mixed_formula (hK : 0 < ht K) :
    mixed K - area K = (T (leftLaw K) + T (rightLaw K)) / 4 := by
  have hp : 0 < ht (shear K) := by rwa [height_shear]
  have ha := area_formula (K := K+shear K) (by rw [height_add]; exact add_pos hK hp)
  rw [area_plus,polar_eq,area_shear,left_add hK hp,right_add hK hp,left_shear hK,right_shear hK,
    E_shift (left_moment hK),E_shift (right_moment hK),height_add,height_shear,
    faceLength_add,faceLength_shear] at ha
  linarith [area_formula hK]

end Sections

end
end Shear

end Papers.HeineShephard
