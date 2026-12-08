/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.ThreeLabelPerturbationAnalysis
import all Papers.arxiv_2611_30220.ThreeLabelPerturbationAnalysis
public import Papers.arxiv_2611_30220.SharpGuessingBound
public import Papers.arxiv_2611_30220.QuadraticCurve

/-! The two genuine inverse bounds in the three-label example near zero perturbation. -/
public section
noncomputable section
open Set Filter Asymptotics
open scoped Topology
namespace Papers.arxiv_2611_30220.ThreeLabelPerturbation
open ClassicalCurve Measurement
open Papers.arxiv_2611_30220.Quadratic (inverse)

private theorem small_right : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo 0 (1 / 12) :=
  Ioo_mem_nhdsGT_of_mem ⟨le_rfl,by norm_num⟩

private theorem leading {f : ℝ → ℝ} {a C : ℝ}
    (h : ∀ e ∈ Ioo 0 (1 / 12 : ℝ), 0 ≤ f e - a * e ^ 2 ∧ f e - a * e ^ 2 ≤ C * e ^ 4) :
    Tendsto (fun e ↦ f e / e ^ 2) (𝓝[>] 0) (𝓝 a) := by
  have hz : Tendsto (fun e : ℝ ↦ e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh : Tendsto (fun e : ℝ ↦ a+C*e^2) (𝓝[>] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := C)).mul (hz.pow 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [small_right] with e he
    exact (le_div_iff₀ (sq_pos_of_pos he.1)).2 (by linarith [(h e he).1])
  · filter_upwards [small_right] with e he
    exact (div_le_iff₀ (sq_pos_of_pos he.1)).2 (by nlinarith [(h e he).2])

theorem spectralDifference_leading :
    Tendsto (fun e : ℝ ↦ spectralDifference e / e ^ 2) (𝓝[>] 0) (𝓝 alpha) := by
  apply leading (C := 48*alpha)
  intro e he
  exact spectralDifference_remainder (by simpa only [abs_of_pos he.1] using he.2.le)

theorem quadratic_remainder {e : ℝ} (he : |e| ≤ 1 / 12) :
    0 ≤ inverse 1 (e ^ 2) - e ^ 2 ∧ inverse 1 (e ^ 2) - e ^ 2 ≤ 3 * e ^ 4 := by
  have he2 := pow_le_pow_left₀ (abs_nonneg e) he 2
  rw [sq_abs] at he2
  have h := Quadratic.inverse_spec 1 (e^2) (show e^2 ∈ Icc 0 (Quadratic.radius 1 / 2) by
    norm_num [Quadratic.radius]; constructor <;> nlinarith [sq_nonneg e])
  let x := inverse 1 (e^2)
  have hr : Quadratic.radius 1 = 2/3 := by norm_num [Quadratic.radius]
  have hx : x ∈ Icc 0 (2/3:ℝ) := by simpa only [x,hr] using h.1
  have heq : x - x^2/(2*(2/3)) = e^2 := by simpa only [x,Quadratic.curve,hr] using h.2
  field_simp at heq
  norm_num at heq
  have hu : x ≤ 2*e^2 := by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  change 0 ≤ x-e^2 ∧ x-e^2 ≤ 3*e^4
  constructor
  · nlinarith [sq_nonneg x]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (show 0 ≤ 2*e^2 by positivity) hx.1)]

theorem quadratic_expansion :
    (fun e ↦ inverse 1 (e ^ 2) - e ^ 2) =O[𝓝[>] (0 : ℝ)] (fun e ↦ e ^ 4) := by
  refine isBigO_iff.mpr ⟨3,?_⟩
  filter_upwards [small_right] with e he
  obtain ⟨hl,hu⟩ := quadratic_remainder (e := e) (by simpa only [abs_of_pos he.1] using he.2.le)
  rw [Real.norm_eq_abs,abs_of_nonneg hl,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ e^4)]
  exact hu

theorem quadratic_leading :
    Tendsto (fun e : ℝ ↦ inverse 1 (e ^ 2) / e ^ 2) (𝓝[>] 0) (𝓝 1) := by
  apply leading (C := 3)
  intro e he
  simpa only [one_mul] using quadratic_remainder (e :=
    e) (by simpa only [abs_of_pos he.1] using he.2.le)

private theorem spectralDifference_tendsto : Tendsto spectralDifference (𝓝[>] 0) (𝓝 0) := by
  have hz : Tendsto (fun e : ℝ ↦ e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := spectralDifference_leading.mul (hz.pow 2)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at h
  apply h.congr'
  filter_upwards [small_right] with e he
  exact div_mul_cancel₀ _ (pow_ne_zero 2 he.1.ne')

theorem spectralDifference_mem_eventually :
    ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < spectralDifference e ∧ spectralDifference e ∈ curveRange 1 := by
  have hupper := spectralDifference_tendsto.eventually_lt_const
    (phi_pos 1 (show 0 < uniformError 1 by norm_num [uniformError]) le_rfl)
  have h := spectralDifference_leading.eventually_const_lt
    (show 0 < alpha from zero_lt_one.trans coefficient_gt_one)
  filter_upwards [small_right,hupper,h] with e he hu hp
  have hpos : 0 < spectralDifference e := by
    simpa only [zero_mul] using (lt_div_iff₀ (sq_pos_of_pos he.1)).mp hp
  exact ⟨hpos,hpos.le,hu.le⟩

/-- A total extension for writing limits. Near zero its first branch is always the true inverse. -/
def spectralBound (e : ℝ) : ℝ := by
  classical
  exact if h : spectralDifference e ∈ curveRange 1 then phiInverse 1 _ h else 0

theorem spectralBound_eq {e : ℝ} (he : spectralDifference e ∈ curveRange 1) :
    spectralBound e = phiInverse 1 _ he := by simp [spectralBound,he]

private theorem bound_tendsto : Tendsto spectralBound (𝓝[>] 0) (𝓝[>] 0) := by
  have hlim : Tendsto spectralBound (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro b hb
      filter_upwards [spectralDifference_mem_eventually] with e he
      rw [spectralBound_eq he.2]
      exact hb.trans_le (phiInverse_mem 1 _ he.2).1
    · intro b hb
      by_cases hh : uniformError 1 < b
      · filter_upwards [spectralDifference_mem_eventually] with e he
        exact (spectralBound_eq he.2).trans_lt ((phiInverse_mem 1 _ he.2).2.trans_lt hh)
      have hm : b ∈ Icc 0 (uniformError 1) := ⟨hb.le,le_of_not_gt hh⟩
      have hq := spectralDifference_tendsto.eventually_lt_const (phi_pos 1 hb hm.2)
      filter_upwards [spectralDifference_mem_eventually,hq] with e he hlt
      have h := phiInverse_strictMono 1 he.2 (phi_maps_to_curveRange 1 hm) hlt
      rw [phiInverse_phi 1 b hm] at h
      rw [spectralBound_eq he.2]
      exact h
  apply tendsto_nhdsWithin_iff.mpr ⟨hlim,?_⟩
  filter_upwards [spectralDifference_mem_eventually] with e he
  rw [spectralBound_eq he.2]
  apply lt_of_le_of_ne (phiInverse_mem 1 _ he.2).1
  intro h
  have hq := phi_phiInverse 1 _ he.2
  rw [← h,phi_zero] at hq
  exact he.1.ne hq

theorem spectralBound_leading :
    Tendsto (fun e : ℝ ↦ spectralBound e / e ^ 2) (𝓝[>] 0) (𝓝 alpha) := by
  have hratio := (phi_div_error_tendsto_one 1).comp bound_tendsto
  have h := spectralDifference_leading.div hratio one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [spectralDifference_mem_eventually] with e he
  change spectralDifference e/e^2/(phi 1 (spectralBound e)/spectralBound e) = _
  rw [spectralBound_eq he.2,phi_phiInverse]
  exact div_div_div_cancel_left₀ _ _ he.1.ne'

theorem spectralBound_expansion :
    (fun e ↦ spectralBound e - alpha * e ^ 2) =o[𝓝[>] (0 : ℝ)] (fun e ↦ e ^ 2) := by
  apply isLittleO_of_tendsto'
  · filter_upwards [small_right] with e he
    exact fun hz ↦ False.elim (pow_ne_zero 2 he.1.ne' hz)
  · have h := spectralBound_leading.sub (tendsto_const_nhds (x := alpha))
    rw [sub_self] at h
    apply h.congr'
    filter_upwards [small_right] with e he
    field_simp [he.1.ne']

/-- For all sufficiently small positive ε the actual subentropy inverse exceeds the
increasing-branch quadratic inverse. The bound here carries its own domain proof. -/
theorem spectralBound_stronger :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∃ h : spectralDifference e ∈ curveRange 1,
      inverse 1 (e ^ 2) < phiInverse 1 (spectralDifference e) h := by
  have h := quadratic_leading.eventually_lt spectralBound_leading coefficient_gt_one
  filter_upwards [small_right,spectralDifference_mem_eventually,h] with e he hq hlt
  exact ⟨hq.2,(spectralBound_eq hq.2) ▸ (div_lt_div_iff_of_pos_right (sq_pos_of_pos he.1)).mp hlt⟩

end Papers.arxiv_2611_30220.ThreeLabelPerturbation
