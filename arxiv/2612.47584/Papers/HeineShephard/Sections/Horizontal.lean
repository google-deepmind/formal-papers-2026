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

public import Papers.HeineShephard.Reduction.Zonoid
public import Papers.HeineShephard.Sections.Shear

namespace Papers.HeineShephard

/-! # Slope laws of the centered Minkowski integral -/

@[expose] public section Center
noncomputable section
open MeasureTheory _root_.Set Filter
open scoped Topology Interval ENNReal

namespace Sections

open Papers.HeineShephard.Arithmetic VolumePolynomials VolumePolynomials.BodySupport
open scoped Pointwise

open Papers.HeineShephard.Arithmetic.Shear

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : K2}

/-- Supporting-line kernel equal to half the absolute slope difference plus half s. -/
def price (s x : ℝ) := (|s-x| + s) / 2

/-- Potential obtained by integrating the supporting-line kernel against the slope measure. -/
def potential (μ : Measure ℝ) (s : ℝ) := ∫ x, price s x ∂μ

theorem integrable_price (hμ : Integrable (fun x => x) μ) (s : ℝ) : Integrable (price s) μ :=
  (((integrable_const s).sub hμ).abs.add (integrable_const s)).div_const 2

theorem price_bound {s t : ℝ} (hst : s < t) (x : ℝ) :
    (Iio s).indicator (fun _ => t-s) x ≤ price t x - price s x ∧
    price t x - price s x ≤ (Iic t).indicator (fun _ => t-s) x := by
  rcases lt_or_ge x s with hx|hx
  · rw [indicator_of_mem (show x ∈ Iio s from hx),
      indicator_of_mem (show x ∈ Iic t from (hx.trans hst).le),price,price,
      abs_of_nonneg (sub_nonneg.mpr (hx.trans hst).le),abs_of_nonneg (sub_nonneg.mpr hx.le)]
    constructor <;> linarith
  rw [indicator_of_notMem (show x ∉ Iio s from not_lt.mpr hx),price,price,
    abs_of_nonpos (sub_nonpos.mpr hx)]
  rcases le_or_gt x t with hy|hy
  · rw [indicator_of_mem (show x ∈ Iic t from hy),abs_of_nonneg (sub_nonneg.mpr hy)]
    constructor <;> linarith
  rw [indicator_of_notMem (show x ∉ Iic t from not_le.mpr hy),abs_of_nonpos (sub_nonpos.mpr hy.le)]
  constructor <;> linarith

theorem potential_tracks (hμ : Integrable (fun x => x) μ) : Tracks μ (potential μ) := by
  intro s t hst
  have hi : Integrable (fun x => price t x - price s x) μ :=
    (integrable_price hμ t).sub (integrable_price hμ s)
  have h₁ := integral_mono ((integrable_const (t-s)).indicator measurableSet_Iio) hi
    (fun x => (price_bound hst x).1)
  have h₂ := integral_mono hi ((integrable_const (t-s)).indicator measurableSet_Iic)
    (fun x => (price_bound hst x).2)
  rw [integral_indicator_const _ measurableSet_Iio,smul_eq_mul] at h₁
  rw [integral_indicator_const _ measurableSet_Iic,smul_eq_mul] at h₂
  rw [potential,potential,← integral_sub (integrable_price hμ _) (integrable_price hμ _)]
  exact ⟨h₁,h₂⟩

/-- Support function of the Minkowski integral of the centered
segments with generators (x,1). -/
def Centered (K : K2) (μ : Measure ℝ) : Prop :=
  ∀ l : L2, support K l = ∫ x, |l (x,1)|/2 ∂μ

omit [IsProbabilityMeasure μ] in
theorem Centered.turn (h : Centered K μ) : Centered (turn K) μ := by
  intro l
  rw [turn_support,h]
  simp

theorem Centered.bottom_eq (h : Centered K μ) : bottom K = -(1/2) := by
  rw [bottom,h]
  norm_num

theorem Centered.height (h : Centered K μ) : ht K = 1 := by
  rw [ht,breadth,h,h]
  norm_num

theorem Centered.potential (h : Centered K μ) (hμ : Integrable (fun x => x) μ) :
    profile K = Sections.potential μ := by
  funext s
  rw [profile,h,h.bottom_eq,Sections.potential]
  simp only [direction_apply,mul_one,price]
  have ha : Integrable (fun x => |s-x|) μ := ((integrable_const s).sub hμ).abs
  rw [integral_div,integral_div,integral_add ha (integrable_const _)]
  simp
  ring

theorem Centered.left (h : Centered K μ) (hμ : Integrable (fun x => x) μ) : leftLaw K = μ := by
  have hc := left_tracks (K := K) (by rw [h.height]; norm_num)
  rw [h.potential hμ] at hc
  exact hc.unique (potential_tracks hμ)

theorem Centered.right (h : Centered K μ) (hμ : Integrable (fun x => x) μ) : rightLaw K = μ := by
  rw [right_eq_left_turn]
  exact h.turn.left hμ

/-- The actual slope laws, including atoms, for the centered integral
of any probability distribution of finite first moment. -/
theorem centered_realization (hμ : Integrable (fun x => x) μ) :
    ∃ K : K2, Centered K μ ∧ ht K = 1 ∧ leftLaw K = μ ∧ rightLaw K = μ ∧ faceLength K = 0 := by
  obtain ⟨K,hK,hs,ha,-⟩ := centered_integral hμ
  have h : Centered K μ := hs
  refine ⟨K,h,hK,h.left hμ,h.right hμ,?_⟩
  have hc := area_formula (K := K) (by rw [hK]; norm_num)
  rw [h.left hμ,h.right hμ,hK,E] at hc
  linarith

end Sections

end
end Center

/-! # Horizontal-section identities in §6 -/

@[expose] public section Horizontal
noncomputable section
open MeasureTheory _root_.Set Filter
open scoped Topology Interval ENNReal

namespace Sections

open Papers.HeineShephard.Arithmetic VolumePolynomials VolumePolynomials.BodySupport
open scoped Pointwise

open Papers.HeineShephard.Arithmetic.Shear

variable {K : K2}

/-- Horizontal sections at heights measured from the lower support line.
Both endpoints have ordinary derivatives almost everywhere for uniform
height. Their pushforwards are probability measures with finite first moment. -/
theorem horizontal_sections (hK : ht K = 1) :
    let m := volume.restrict (Icc (0:ℝ) 1)
    let μ₁ := m.map (deriv (lower K))
    let μ₂ := m.map (deriv (upper K))
    (∀ y ∈ Icc (0:ℝ) 1, {x : ℝ | (x,bottom K+y) ∈ K} = Icc (lower K y) (upper K y)) ∧
    (∀ᵐ y ∂m, DifferentiableAt ℝ (lower K) y ∧ DifferentiableAt ℝ (upper K) y) ∧
    IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
    Integrable (fun x => x) μ₁ ∧ Integrable (fun x => x) μ₂ := by
  have hp : 0 < ht K := by rw [hK]; norm_num
  have h₁ := (lower_curve hp).ae_diff
  have h₂ := upper_ae hp
  have h₃ := left_moment hp
  have h₄ := right_moment hp
  unfold leftLaw at h₃
  unfold rightLaw at h₄
  rw [hK] at h₁ h₂ h₃ h₄
  exact ⟨fun y hy => level_eq (by rwa [hK]),h₁.and h₂,slopes_probability _,
    slopes_probability _,h₃,h₄⟩

/-- The displayed area and shear identities of §6, with the two
horizontal support-face lengths and the pushforwards of the actual
derivatives. No interior or smoothness hypothesis is needed. -/
theorem identities (hK : ht K = 1) :
    let μ₁ := (volume.restrict (Icc (0:ℝ) 1)).map (deriv (lower K))
    let μ₂ := (volume.restrict (Icc (0:ℝ) 1)).map (deriv (upper K))
    let ℓ := volume.real {x : ℝ | (x,-support K (-yAxis)) ∈ K} +
             volume.real {x : ℝ | (x,support K yAxis) ∈ K}
    area K = (E μ₁ + E μ₂) / 4 + ℓ / 2 ∧
    mixed K - area K = (T μ₁ + T μ₂) / 4 := by
  have hp : 0 < ht K := by rw [hK]; norm_num
  have ha := area_formula hp
  have hm := mixed_formula hp
  unfold leftLaw rightLaw at ha hm
  rw [hK,one_mul,faceLength_support] at ha
  rw [hK] at hm
  exact ⟨ha,hm⟩

/-- The centered segment integral realizes the prescribed law on both
sides of one height-one body, with zero horizontal face length. -/
theorem realize_law {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x) μ) :
    ∃ K : K2, ht K = 1 ∧ (∀ l : L2, support K l = ∫ x, |l (x,1)|/2 ∂μ) ∧
      (volume.restrict (Icc (0:ℝ) 1)).map (deriv (lower K)) = μ ∧
      (volume.restrict (Icc (0:ℝ) 1)).map (deriv (upper K)) = μ ∧
      volume.real {x : ℝ | (x,-support K (-yAxis)) ∈ K} +
        volume.real {x : ℝ | (x,support K yAxis) ∈ K} = 0 := by
  obtain ⟨K,hs,hK,hl,hr,hf⟩ := centered_realization hμ
  unfold leftLaw at hl
  unfold rightLaw at hr
  rw [hK] at hl hr
  rw [faceLength_support] at hf
  exact ⟨K,hK,hs,hl,hr,hf⟩

theorem faceLength_nonnegative (K : K2) : 0 ≤ faceLength K :=
  add_nonneg measureReal_nonneg measureReal_nonneg

theorem left_probability (hK : ht K = 1) : IsProbabilityMeasure (leftLaw K) := by
  rw [leftLaw,hK]
  infer_instance

theorem right_probability (hK : ht K = 1) : IsProbabilityMeasure (rightLaw K) := by
  rw [rightLaw,hK]
  infer_instance

/-- The support values determine one centered body. Consequently the
vanishing of the horizontal faces holds for every such realization. -/
theorem Centered.zero_faces {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : Centered K μ) (hμ : Integrable (fun x => x) μ) : faceLength K = 0 := by
  obtain ⟨P,he,-,-,-,hp⟩ := centered_realization hμ
  have hk : K = P := MixedVolume.SeriesSupport.ext K P (fun l => (hs l).trans (he l).symm)
  rwa [hk]

/-- Exact cost reduction for every normalized body. -/
theorem cost_identity (hK : ht K = 1) (l : ℝ) :
    cost l K = (lawCost l (leftLaw K) + lawCost l (rightLaw K)) / 4 + l * faceLength K / 2 := by
  let := left_probability hK
  let := right_probability hK
  have hp : 0 < ht K := by rw [hK]; norm_num
  have ha := area_formula hp
  rw [hK,one_mul] at ha
  have h₁ : lawCost l (leftLaw K) = T (leftLaw K) + l * E (leftLaw K) :=
    lawCost_formula (left_moment hp) l
  have h₂ : lawCost l (rightLaw K) = T (rightLaw K) + l * E (rightLaw K) :=
    lawCost_formula (right_moment hp) l
  rw [h₁,h₂,cost,mixed_formula hp,ha]
  ring

/-- Equality at positive price forces both derivative laws to minimize
the real-law objective, and both horizontal faces to have length zero. -/
theorem cost_minimum_iff (hK : ht K = 1) {l : ℝ} (hl : 0 < l) :
    cost l K = g l ↔
      lawCost l (leftLaw K) = 2 * g l ∧ lawCost l (rightLaw K) = 2 * g l ∧ faceLength K = 0 := by
  let := left_probability hK
  let := right_probability hK
  have hp : 0 < ht K := by rw [hK]; norm_num
  rw [cost_identity hK]
  constructor
  · intro he
    have h₁ := lawCost_lower hl (left_moment hp)
    have h₂ := lawCost_lower hl (right_moment hp)
    have h₃ := mul_nonneg hl.le (faceLength_nonnegative K)
    refine ⟨by linarith,by linarith,?_⟩
    exact (mul_eq_zero.mp (show l * faceLength K = 0 by linarith)).resolve_left hl.ne'
  · rintro ⟨h₁,h₂,h₃⟩
    rw [h₁,h₂,h₃]
    ring

end Sections

end
end Horizontal

end Papers.HeineShephard
