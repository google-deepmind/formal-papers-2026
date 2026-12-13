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

public import Papers.EulerEjections.Newton
public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# An expanding Euler ray for each nonnegative energy

Use s = √r as the clock parameter. Physical time is an integral of a continuous
even function. We invert its strictly increasing primitive on the whole line.
The inverse is only differentiated at positive time.
-/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace Papers.EulerEjections

/-- Time derivative with respect to the square root of the radius. -/
@[expose] def tick (U h s : ℝ) := 2*s^2/Real.sqrt (2*h*s^2 + 2*U)
/-- Elapsed time as a function of the square root of the radius. -/
@[expose] def clock (U h s : ℝ) := ∫ z in (0:ℝ)..s, tick U h z

namespace Clock

variable {U h : ℝ} (hu : 0 < U) (hh : 0 ≤ h)
include hu hh

lemma tick_cont : Continuous (tick U h) :=
  (continuous_const.mul (continuous_id.pow 2)).div
    ((continuous_const.mul (continuous_id.pow 2)).add continuous_const).sqrt
    (fun s => (Real.sqrt_pos.mpr (show 0 < 2*h*s^2 + 2*U by positivity)).ne')

lemma tick_pos {s : ℝ} (hs : s ≠ 0) : 0 < tick U h s := by
  unfold tick
  positivity

lemma diff (s : ℝ) : HasDerivAt (clock U h) (tick U h s) s :=
  ((tick_cont hu hh).integral_hasStrictDerivAt 0 s).hasDerivAt

lemma cont : Continuous (clock U h) := continuous_iff_continuousAt.mpr
  fun s => (diff hu hh s).continuousAt

lemma delta (a b : ℝ) :
    clock U h a + (∫ s in a..b, tick U h s) = clock U h b :=
  intervalIntegral.integral_add_adjacent_intervals
    ((tick_cont hu hh).intervalIntegrable _ _) ((tick_cont hu hh).intervalIntegrable _ _)

lemma increasing : StrictMono (clock U h) := by
  intro a b hab
  have hlt : (∫ _s in a..b, (0:ℝ)) < ∫ s in a..b, tick U h s := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hab continuousOn_const (tick_cont hu hh).continuousOn
    · intro t _
      unfold tick
      positivity
    · by_cases ha : a = 0
      · exact ⟨b, right_mem_Icc.mpr hab.le, tick_pos hu hh (ha.symm.trans_lt hab).ne'⟩
      · exact ⟨a, left_mem_Icc.mpr hab.le, tick_pos hu hh ha⟩
  simp only [intervalIntegral.integral_zero] at hlt
  linarith only [delta hu hh a b,hlt]

lemma tick_lower {s : ℝ} (hs : 1 ≤ s) :
    2/Real.sqrt (2*h + 2*U) ≤ tick U h s := by
  have hs' : 1 ≤ s^2 := one_le_pow₀ hs
  have h0 : 0 < s^2 := lt_of_lt_of_le zero_lt_one hs'
  have hu' : 0 < 2*h + 2*U := by positivity
  have hmul : 2*h*s^2 + 2*U ≤ (s^2)^2 * (2*h+2*U) := by
    have h1 := mul_le_mul_of_nonneg_left hs' h0.le
    have h2 : s^2 ≤ (s^2)^2 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right h2 hh,
      mul_le_mul_of_nonneg_right (hs'.trans h2) hu.le]
  have hd := Real.sqrt_le_sqrt hmul
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h0.le] at hd
  rw [tick, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hd]

omit hu hh in
@[simp] lemma zero (u j : ℝ) : clock u j 0 = 0 := by simp [clock]

omit hu hh in
lemma odd (u j s : ℝ) : clock u j (-s) = -clock u j s := by
  have H := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := s) (tick u j)
  simp only [neg_zero, tick, neg_sq] at H
  rw [clock,clock,intervalIntegral.integral_symm]
  simp only [tick,H]

lemma onto : Function.Surjective (clock U h) := by
  intro t
  let c := 2/Real.sqrt (2*h + 2*U)
  have hc : 0 < c := by unfold c; positivity
  let b := 1 + |t|/c
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have h1 : 0 ≤ clock U h 1 := (zero U h).symm.le.trans
    ((increasing hu hh).monotone zero_le_one)
  have h2 : |t| ≤ clock U h b := by
    have hint : ∫ _s in (1:ℝ)..b, c ≤ ∫ s in (1:ℝ)..b, tick U h s :=
      intervalIntegral.integral_mono_on hb intervalIntegrable_const
        ((tick_cont hu hh).intervalIntegrable _ _) (fun _ hs => tick_lower hu hh hs.1)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show b - 1 = |t|/c by unfold b; ring, div_mul_cancel₀ _ hc.ne'] at hint
    linarith only [delta hu hh 1 b,hint,h1]
  have hx : t ∈ Icc (clock U h (-b)) (clock U h b) := by
    rw [odd]
    exact ⟨(neg_le_neg h2).trans (neg_abs_le t), (le_abs_self t).trans h2⟩
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc (neg_le_self hb0) (cont hu hh).continuousOn hx
  exact ⟨s,hs⟩

/-- Inverse of the strictly increasing signed time integral. -/
@[expose] def inverse (hu : 0 < U) (hh : 0 ≤ h) : ℝ ≃o ℝ :=
  (StrictMono.orderIsoOfSurjective (clock U h) (increasing hu hh) (onto hu hh)).symm

lemma right (t : ℝ) : clock U h (inverse hu hh t) = t :=
  (inverse hu hh).symm_apply_apply t

lemma atZero : inverse hu hh 0 = 0 :=
  (increasing hu hh).injective ((right hu hh 0).trans (zero U h).symm)

lemma pos {t : ℝ} (ht : 0 < t) : 0 < inverse hu hh t :=
  (atZero hu hh).symm.trans_lt ((inverse hu hh).strictMono ht)

lemma inv_diff {t : ℝ} (ht : 0 < t) :
    HasDerivAt (inverse hu hh) (tick U h (inverse hu hh t))⁻¹ t :=
  HasDerivAt.of_local_left_inverse (inverse hu hh).continuous.continuousAt (diff hu hh _)
    (tick_pos hu hh (pos hu hh ht).ne').ne' (.of_forall (right hu hh))

/-- Radius obtained by squaring the inverse clock. -/
@[expose] def r (hu : 0 < U) (hh : 0 ≤ h) (t : ℝ) := (inverse hu hh t)^2
/-- Outward radial speed at positive times. -/
@[expose] def v (hu : 0 < U) (hh : 0 ≤ h) (t : ℝ) :=
  Real.sqrt (2*h*(inverse hu hh t)^2 + 2*U) / inverse hu hh t

lemma collision : r hu hh 0 = 0 := by simp [r,atZero]

theorem ray {T : ℝ} (ht : 0 < T) : Ray U h T (r hu hh) (v hu hh) := by
  refine ⟨ht, ((inverse hu hh).continuous.pow 2).continuousOn,
    fun t hx => sq_pos_of_pos (pos hu hh hx.1), fun t hx => ?_, fun t hx => ?_, fun t hx => ?_⟩
  · exact div_nonneg (Real.sqrt_nonneg _) (pos hu hh hx.1).le
  · have hp := pos hu hh hx.1
    convert! (inv_diff hu hh hx.1).pow 2 using 1
    unfold v tick
    norm_num
    field_simp
  · have hp := pos hu hh hx.1
    unfold v r
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp

lemma reaches {R : ℝ} (hR : 0 < R) :
    0 < clock U h (Real.sqrt R) ∧ r hu hh (clock U h (Real.sqrt R)) = R := by
  refine ⟨(zero U h).symm.trans_lt ((increasing hu hh) (Real.sqrt_pos.mpr hR)), ?_⟩
  unfold r
  rw [(increasing hu hh).injective (right hu hh _), Real.sq_sqrt hR.le]

end Clock

theorem Gaps.all_energies (F : Gaps) {h T : ℝ} (hh : 0 ≤ h) (ht : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e n : E}
    (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : ⟪e, n⟫ = 0) :
    F.Least h T (F.line (Clock.r F.frame.U_pos hh) (Clock.v F.frame.U_pos hh) e) ↔
      8*F.frame.L ≤ 9*F.frame.U :=
  F.criterion hh he hn hen (Clock.ray _ _ ht) (Clock.collision _ _)

end Papers.EulerEjections
