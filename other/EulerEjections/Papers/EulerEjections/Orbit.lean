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

public import Papers.EulerEjections.Action

/-!
# Attainment on outgoing Euler rays

Only the first-order ejection law is required. Integrability of speed and of
action at collision, and absolute continuity, are consequences and not inputs.
-/
public section
noncomputable section
open MeasureTheory Set Filter
namespace Papers.EulerEjections

lemma ae_interior (a b : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioo

lemma monotone_primitive {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hn : ∀ t ∈ Ioo a b, 0 ≤ g t) :
    IntervalIntegrable g volume a b ∧ (∫ t in a..b, g t) = f b - f a := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (intervalIntegral.integrableOn_deriv_of_nonneg hc hd hn)
  exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi⟩

lemma ac_of_nonneg_deriv {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hn : ∀ t ∈ Ioo a b, 0 ≤ g t) :
    AbsolutelyContinuousOnInterval f a b := by
  have hi := (monotone_primitive hab hc hd hn).1
  apply ((hi.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc)).add
    (ac_constant (f a) a b)).congr
  rw [uIcc_of_le hab]
  intro t ht
  change (∫ x in a..t, g x) + f a = f t
  rw [(monotone_primitive ht.1 (hc.mono (Icc_subset_Icc_right ht.2))
    (fun x hx => hd x ⟨hx.1, hx.2.trans_le ht.2⟩)
    (fun x hx => hn x ⟨hx.1, hx.2.trans_le ht.2⟩)).2]
  ring

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Continuous expanding radius with the prescribed interior energy law. -/
structure Ray (U h T : ℝ) (r v : ℝ → ℝ) : Prop where
  time : 0 < T
  cont : ContinuousOn r (Icc 0 T)
  pos : ∀ t ∈ Ioo 0 T, 0 < r t
  outward : ∀ t ∈ Ioo 0 T, 0 ≤ v t
  vel : ∀ t ∈ Ioo 0 T, HasDerivAt r (v t) t
  energy : ∀ t ∈ Ioo 0 T, v t ^ 2 = 2*h + 2*U/r t

namespace Ray

variable {U h T : ℝ} {r v : ℝ → ℝ} (H : Ray U h T r v)
include H

lemma ac : AbsolutelyContinuousOnInterval r 0 T :=
  ac_of_nonneg_deriv H.time.le H.cont H.vel H.outward

lemma primitive_velocity {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => value U h (r s ^ 2)) (v t ^ 2) t := by
  have hr := H.pos t ht
  have hv := H.outward t ht
  have hd : HasDerivAt (fun s => r s ^ 2) (2*(r t * v t)) t := by
    convert! (H.vel t ht).pow 2 using 1
    norm_num
    ring
  have hd' := value_chain U h hd (by positivity)
  rw [Real.sqrt_sq hr.le] at hd'
  have hsq : 2*h*r t + 2*U = v t ^ 2 * r t := by
    rw [H.energy t ht]
    field_simp
  rw [slope, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hv] at hd'
  convert! hd' using 1
  field_simp

end Ray

namespace Euler

variable (D : Euler ι) {T h : ℝ} {e : E} {r v : ℝ → ℝ}

/-- Homothetic path with vanishing transverse component. -/
@[expose] def axis (r v : ℝ → ℝ) (e : E) : Path E :=
  ⟨fun t => r t • e, fun _ => 0, fun t => v t • e, fun _ => 0⟩

lemma size_axis (s : ℝ) (he : ‖e‖ = 1) :
    size (s • e) (0:E) = s^2 := by
  simp [size, norm_smul, he, Real.norm_eq_abs, sq_abs]

lemma axis_cost (H : Ray D.U h T r v) (he : ‖e‖ = 1) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    D.density h (axis r v e) t = v t ^ 2 := by
  simp only [density, cost, axis, D.V_axis, norm_zero, norm_smul, he, Real.norm_eq_abs,
    mul_one, sq_abs, abs_of_pos (H.pos t ht)]
  rw [H.energy t ht]
  ring

lemma axis_attains (H : Ray D.U h T r v) (he : ‖e‖ = 1) :
    D.Finite h T (axis r v e) ∧
    D.action h T (axis r v e) = value D.U h (r T ^ 2) - value D.U h (r 0 ^ 2) := by
  have hi := monotone_primitive (f := fun t => value D.U h (r t ^ 2))
    (g := D.density h (axis r v e)) H.time.le
    ((value_cont D.U h).comp_continuousOn (H.cont.pow 2))
    (fun t ht => by rw [D.axis_cost H he ht]; exact H.primitive_velocity ht)
    (fun t ht => by rw [D.axis_cost H he ht]; exact sq_nonneg _)
  refine ⟨⟨H.time, H.ac.smul (ac_constant e 0 T), ac_constant _ _ _, ?_, hi.1⟩, hi.2⟩
  filter_upwards [ae_interior 0 T] with t ht
  refine ⟨(H.vel t ht).smul_const e, hasDerivAt_const t 0, ?_⟩
  intro i
  simpa [axis, norm_smul, he, Real.norm_eq_abs, abs_of_pos (H.pos t ht)] using H.pos t ht

/-- Euler sufficiency, including equality and arbitrary positive competitor duration. -/
theorem minimizes [Nonempty ι] (hg : D.Good) (hh : 0 ≤ h) (he : ‖e‖ = 1)
    (H : Ray D.U h T r v) :
    D.Minimizes h T (axis r v e) := by
  obtain ⟨hf,heq⟩ := D.axis_attains H he
  refine ⟨hf, fun S Q hQ hx hy hx' hy' => ?_⟩
  have hlo := D.lower_bound hg hh hQ
  rw [hx,hy,hx',hy'] at hlo
  simp only [axis, size_axis _ he] at hlo
  exact heq.le.trans hlo

end Euler
end Papers.EulerEjections
