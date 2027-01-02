/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # A real change of variables for companion Marchenko–Pastur integrals -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Set

private noncomputable def mpCoordinate (a b q : ℝ) : ℝ := (a+b*q^2)/(1+q^2)

private theorem mpCoordinate_differences (a b q : ℝ) :
    b-mpCoordinate a b q = (b-a)/(1+q^2) ∧
    mpCoordinate a b q-a = (b-a)*q^2/(1+q^2) := by
  have h : 1+q^2 ≠ 0 := by positivity
  unfold mpCoordinate
  constructor <;> field_simp [h] <;> ring

private theorem mpCoordinate_image {a b : ℝ} (hab : a < b) :
    mpCoordinate a b '' Ioi 0 = Ioo a b := by
  ext s
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨hr,hl⟩ := mpCoordinate_differences a b q
    have hq₁ : 0 < q := hq
    have hba := sub_pos.mpr hab
    exact ⟨sub_pos.mp (hl ▸ (by positivity)),sub_pos.mp (hr ▸ (by positivity))⟩
  · intro hs
    let q := Real.sqrt ((s-a)/(b-s))
    have hsa := sub_pos.mpr hs.1
    have hbs := sub_pos.mpr hs.2
    have hq : 0 < q := Real.sqrt_pos.mpr (div_pos hsa hbs)
    have hqs : q^2 = (s-a)/(b-s) := Real.sq_sqrt (div_pos hsa hbs).le
    refine ⟨q,hq,?_⟩
    apply (div_eq_iff (show 1+q^2 ≠ 0 by positivity)).mpr
    rw [hqs]
    field_simp [hbs.ne']
    ring

private theorem mpCoordinate_injOn {a b : ℝ} (hab : a < b) :
    InjOn (mpCoordinate a b) (Ioi 0) := by
  intro q hq v hv he
  have h := he
  change (a+b*q^2)/(1+q^2) = (a+b*v^2)/(1+v^2) at h
  rw [div_eq_div_iff (by positivity : 1+q^2 ≠ 0) (by positivity : 1+v^2 ≠ 0)] at h
  have hdiff : (b-a)*(q^2-v^2) = 0 := by linarith only [h]
  have hsq := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hab.ne')
  exact (sq_eq_sq₀ (le_of_lt (show 0 < q from hq)) (le_of_lt (show 0 < v from hv))).mp
    (sub_eq_zero.mp hsq)

private theorem mpCoordinate_hasDerivAt (a b q : ℝ) :
    HasDerivAt (mpCoordinate a b) (2*(b-a)*q/(1+q^2)^2) q := by
  have hq := (hasDerivAt_id q).pow 2
  have h := ((hq.const_mul b).const_add a).div (hq.const_add 1) (by positivity : 1+q^2 ≠ 0)
  convert h using 1
  · rfl
  · simp [id]
    ring

/-- Substituting s=(a+bq²)/(1+q²) sends q>0 bijectively onto (a,b).
The square-root density then gives an elementary rational half-line integral. -/
theorem companionMP_integral_substitution {a b y d : ℝ}
    (hab : a < b) (ha : 0 ≤ y+d*a) (hb : 0 < y+d*b) :
    (∫ s in Ioo a b, Real.sqrt ((b-s)*(s-a))/(y+d*s)) =
      2*(b-a)^2 * ∫ q in Ioi (0:ℝ), q^2 / ((1+q^2)^2*((y+d*a)+(y+d*b)*q^2)) := by
  rw [← mpCoordinate_image hab, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun q _ ↦ (mpCoordinate_hasDerivAt a b q).hasDerivWithinAt) (mpCoordinate_injOn hab),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro q hq
  have hq₀ : 0 < q := hq
  have hq₂ : 0 < 1+q^2 := by positivity
  have hba := sub_pos.mpr hab
  obtain ⟨hr,hl⟩ := mpCoordinate_differences a b q
  have hrad : (b-mpCoordinate a b q)*(mpCoordinate a b q-a) = ((b-a)*q/(1+q^2))^2 := by
    rw [hr,hl]
    ring
  have hdiv : y+d*mpCoordinate a b q = ((y+d*a)+(y+d*b)*q^2)/(1+q^2) := by
    unfold mpCoordinate
    field_simp [hq₂.ne']
    ring
  have hplus : 0 < (y+d*a)+(y+d*b)*q^2 := add_pos_of_nonneg_of_pos ha
    (mul_pos hb (sq_pos_of_pos hq₀))
  simp only [abs_of_pos (by positivity : 0 < 2*(b-a)*q/(1+q^2)^2),smul_eq_mul,
    hrad,Real.sqrt_sq (by positivity : 0 ≤ (b-a)*q/(1+q^2)),hdiv]
  field_simp [hq₂.ne',hplus.ne']

end Papers.arxiv_2612_50207
