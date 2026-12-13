/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   A sharp free-time criterion for Euler ejections (v1, December 2026).
   Ryan Duff, research direction. AI-assisted research, proofs and text.
   https://github.com/flyryan/three-body-lean/releases/tag/euler-ejections-v1
   Source text licensed where applicable under CC BY 4.0, without warranties.
   https://creativecommons.org/licenses/by/4.0/
   Changes: AI-generated Lean formalization and package adaptation.
   Adapted from flyryan/three-body-lean, aec71ef. See README.md for provenance.
   No endorsement implied.
-/

public import Papers.EulerEjections.Model
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Tactic.FunProp

/-!
# Free-time comparison, allowing singular endpoints

A finite path is absolutely continuous with its indicated velocities almost
everywhere. Separations must be positive almost everywhere. This last condition
matters since real division in Lean is total, including at zero.
-/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
namespace Papers.EulerEjections

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma ac_constant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ => c) a b :=
  (contDiffOn_const (𝕜 := ℝ) (n := 1)).absolutelyContinuousOnInterval

omit [InnerProductSpace ℝ E] in
lemma ac_sq {a b : ℝ} {f : ℝ → E} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖f t‖^2) a b := by
  have lip : LipschitzWith 1 (fun x : E => ‖x‖) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y
  have hn := lip.comp_absolutelyContinuousOnInterval hf
  simpa only [pow_two, Function.comp_def] using! hn.mul hn

lemma ac_compact {g f : ℝ → ℝ} {a b l u : ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc l u))
    (hf : AbsolutelyContinuousOnInterval f a b) (hb : MapsTo f (uIcc a b) (Icc l u)) :
    AbsolutelyContinuousOnInterval (fun t => g (f t)) a b := by
  obtain ⟨_,h⟩ := hg.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  exact h.comp_absolutelyContinuousOnInterval hb hf

/-- Integrating an a.e. differential estimate. -/
lemma integrate_bound {A F : ℝ → ℝ} {T : ℝ}
    (ht : 0 ≤ T) (hf : AbsolutelyContinuousOnInterval F 0 T)
    (ha : IntervalIntegrable A volume 0 T)
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 T), deriv F t ≤ A t) :
    F T - F 0 ≤ ∫ t in (0:ℝ)..T, A t := by
  rw [← hf.integral_deriv_eq_sub]
  exact intervalIntegral.integral_mono_ae_restrict ht hf.intervalIntegrable_deriv ha h

/-- A continuous primitive, regular even at zero after the square-root substitution. -/
@[expose] def primitive (U h s : ℝ) := ∫ z in (0:ℝ)..s, 2 * Real.sqrt (2*h*z^2 + 2*U)

lemma primitive_deriv (U h s : ℝ) :
    HasDerivAt (primitive U h) (2 * Real.sqrt (2*h*s^2 + 2*U)) s := by
  have hc : Continuous (fun z : ℝ => 2 * Real.sqrt (2*h*z^2 + 2*U)) := by fun_prop
  exact (hc.integral_hasStrictDerivAt 0 s).hasDerivAt

lemma primitive_smooth (U h : ℝ) : ContDiff ℝ 1 (primitive U h) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun s => (primitive_deriv U h s).differentiableAt, ?_⟩
  simp_rw [show deriv (primitive U h) =
    fun z => 2 * Real.sqrt (2*h*z^2 + 2*U) from funext fun z => (primitive_deriv U h z).deriv]
  fun_prop

/-- The input is weighted squared size. -/
@[expose] def value (U h d : ℝ) := primitive U h (Real.sqrt (Real.sqrt d))

@[simp] lemma value_zero (U h : ℝ) : value U h 0 = 0 := by
  simp [value, primitive]

lemma value_cont (U h : ℝ) : Continuous (value U h) :=
  (primitive_smooth U h).continuous.comp (Real.continuous_sqrt.comp Real.continuous_sqrt)

lemma value_ac {a b ε : ℝ} {f : ℝ → ℝ} (U h : ℝ) (he : 0 < ε)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hl : ∀ t, ε ≤ f t) :
    AbsolutelyContinuousOnInterval (fun t => value U h (f t)) a b := by
  obtain ⟨C,hC⟩ := hf.exists_bound
  apply ac_compact (l := ε) (u := C) _ hf (fun t ht => ⟨hl t, (le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs] using hC t ht)⟩)
  have hsq : ContDiffOn ℝ 1 (fun t : ℝ => Real.sqrt t) (Icc ε C) :=
    contDiffOn_id.sqrt fun t ht => (he.trans_le ht.1).ne'
  exact (primitive_smooth U h).comp_contDiffOn
    (hsq.sqrt fun t ht => (Real.sqrt_pos.mpr (he.trans_le ht.1)).ne')

/-- Scalar factor in the gradient of the regularized action bound. -/
@[expose] def slope (U h r : ℝ) := Real.sqrt (2*h*r + 2*U) / (r * Real.sqrt r)

lemma slope_sq {U h r : ℝ} (hu : 0 < U) (hh : 0 ≤ h) (hr : 0 < r) :
    (slope U h r)^2 = 2*h/r^2 + 2*U/r^3 := by
  rw [slope, div_pow, mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt (by positivity)]
  field_simp

lemma value_chain {f : ℝ → ℝ} {t v : ℝ} (U h : ℝ)
    (hf : HasDerivAt f (2 * v) t) (hp : 0 < f t) :
    HasDerivAt (fun x => value U h (f x)) (slope U h (Real.sqrt (f t)) * v) t := by
  have hr := Real.sqrt_pos.mpr hp
  have hd := (hf.sqrt hp.ne').sqrt hr.ne'
  have hx := (primitive_deriv U h _).comp t hd
  rw [Real.sq_sqrt hr.le] at hx
  convert! hx using 1
  unfold slope
  field_simp

namespace Euler

variable (D : Euler ι)

/-- Instantaneous kinetic and potential cost including the time penalty. -/
@[expose] def cost (h : ℝ) (x y v w : E) := (‖v‖^2 + ‖w‖^2)/2 + D.V x y + h

/-- Two curves with specified almost-everywhere velocity representatives. -/
structure Path (E : Type*) where
  /-- First position coordinate. -/
  x : ℝ → E
  /-- Second position coordinate. -/
  y : ℝ → E
  /-- Velocity assigned to the first coordinate. -/
  v : ℝ → E
  /-- Velocity assigned to the second coordinate. -/
  w : ℝ → E

/-- Cost evaluated along a path. -/
@[expose] def density (h : ℝ) (P : Path E) (t : ℝ) := D.cost h (P.x t) (P.y t) (P.v t) (P.w t)
/-- Integrated cost over the given duration. -/
@[expose] def action (h T : ℝ) (P : Path E) := ∫ t in (0:ℝ)..T, D.density h P t

/-- Positive duration, absolute continuity, regularity and finite cost. -/
structure Finite (h T : ℝ) (P : Path E) : Prop where
  time : 0 < T
  xac : AbsolutelyContinuousOnInterval P.x 0 T
  yac : AbsolutelyContinuousOnInterval P.y 0 T
  aed : ∀ᵐ t ∂volume.restrict (Icc 0 T),
    HasDerivAt P.x (P.v t) t ∧ HasDerivAt P.y (P.w t) t ∧ D.Regular (P.x t) (P.y t)
  integ : IntervalIntegrable (D.density h P) volume 0 T

/-- Global comparison with all finite paths sharing the endpoints. -/
@[expose] def Minimizes (h T : ℝ) (P : Path E) : Prop :=
  D.Finite h T P ∧ ∀ (S : ℝ) (Q : Path E), D.Finite h S Q →
    Q.x 0 = P.x 0 → Q.y 0 = P.y 0 → Q.x S = P.x T → Q.y S = P.y T →
    D.action h T P ≤ D.action h S Q

/-- Smoothed differential estimate along an actual path. -/
lemma smoothed [Nonempty ι] {h T ε : ℝ} {P : Path E} (hg : D.Good) (hh : 0 ≤ h)
    (hf : D.Finite h T P) (he : 0 < ε) :
    value D.U h (size (P.x T) (P.y T) + ε) - value D.U h (size (P.x 0) (P.y 0) + ε)
    ≤ D.action h T P := by
  let f (t : ℝ) := size (P.x t) (P.y t) + ε
  have hl (t : ℝ) : ε ≤ f t := le_add_of_nonneg_left (size_nonneg _ _)
  have hac : AbsolutelyContinuousOnInterval f 0 T := by
    unfold f size
    exact ((ac_sq hf.xac).add ((ac_sq hf.yac).const_mul (3/4))).add (ac_constant _ _ _)
  apply integrate_bound hf.time.le (value_ac D.U h he hac hl) hf.integ
  filter_upwards [hf.aed] with t ht
  obtain ⟨hx,hy,hreg⟩ := ht
  have hd : HasDerivAt f (2*(⟪P.x t,P.v t⟫ + 3/4 * ⟪P.y t,P.w t⟫)) t := by
    convert! ((hx.norm_sq.add (hy.norm_sq.const_mul (3/4))).add_const ε) using 1
    ring
  have hr := he.trans_le (hl t)
  rw [(value_chain D.U h hd hr).deriv]
  exact D.calibrate hg _ _ (Real.sqrt_pos.mpr hr) hh hreg
    (by rw [Real.sq_sqrt hr.le]; exact le_add_of_nonneg_right he.le)
    (slope_sq D.U_pos hh (Real.sqrt_pos.mpr hr))

/-- Global comparison for arbitrary finite paths in a real inner product space. -/
theorem lower_bound [Nonempty ι] {h T : ℝ} {P : Path E}
    (hg : D.Good) (hh : 0 ≤ h) (hf : D.Finite h T P) :
    value D.U h (size (P.x T) (P.y T)) - value D.U h (size (P.x 0) (P.y 0))
    ≤ D.action h T P := by
  have hc (s : ℝ) :
      Tendsto (fun ε => value D.U h (s + ε)) (𝓝[>] (0:ℝ)) (𝓝 (value D.U h s)) := by
    have h0 : ContinuousWithinAt (fun ε => value D.U h (s + ε)) (Ioi 0) 0 :=
      ((value_cont D.U h).comp (continuous_const.add continuous_id)).continuousWithinAt
    simpa only [ContinuousWithinAt, add_zero] using h0
  apply le_of_tendsto ((hc _).sub (hc _))
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact D.smoothed hg hh hf he

end Euler
end Papers.EulerEjections
