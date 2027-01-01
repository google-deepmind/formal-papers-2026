/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.BandInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! Sharp entropy bound with zero probabilities allowed on either side. -/
noncomputable section
open Complex Real Filter Set Metric Topology Asymptotics
namespace QuantumLearning.Band

open MeasureTheory

/-- A log gain and the associated nonnegative contribution to relative entropy.
For a null reference mass, this gain is set to zero. -/
def logGain (p r : ℝ) : ℝ := if p = 0 then 0 else -(Real.log (r/p))/2

/-- `atom` is given by `2 * (logGain p r * p) + (r - p)`. -/
def atom (p r : ℝ) : ℝ := 2 * (logGain p r * p) + (r - p)

/-- `extAtom` is given by `if 0 < p ∧ r = 0 then ⊤ else ENNReal.ofReal (atom p r)`. -/
def extAtom (p r : ℝ) : ENNReal :=
  if 0 < p ∧ r = 0 then ⊤ else ENNReal.ofReal (atom p r)

variable {p q r d ε : ℝ}

lemma atom_formula (hp : 0 < p) :
    atom p r = p * Real.log (p/r) + (r-p) := by
  rw [atom,logGain,ite_eq_right hp.ne',← Real.log_inv, inv_div]
  ring

lemma atom_nonneg (hp : 0 ≤ p) (hr : 0 ≤ r) (h : 0 < p → 0 < r) :
    0 ≤ atom p r := by
  rcases hp.eq_or_lt with h0|hp
  · simpa [atom,←h0] using hr
  have hl := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (h hp) hp)) hp.le
  rw [mul_sub,mul_div_cancel₀ _ hp.ne',mul_one] at hl
  rw [atom,logGain,ite_eq_right hp.ne']
  linarith

lemma gain_le (hp : 0 ≤ p) (hq : q ≤ r) (h : 0 < p → 0 < r) (hd : d ^ 2 ≤ p * q) :
    Real.exp (logGain p r) * d ≤ p := by
  rcases hp.eq_or_lt with h0|hp
  · subst p
    simp [logGain]
    nlinarith
  have hr := h hp
  rw [logGain,ite_eq_right hp.ne']
  apply le_of_sq_le_sq _ hp.le
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,
      show -(Real.log (r/p))/2 + -(Real.log (r/p))/2 = -(Real.log (r/p)) by ring,
      Real.exp_neg, Real.exp_log (div_pos hr hp), inv_div]
  have hh := hd.trans (mul_le_mul_of_nonneg_left hq hp.le)
  calc
    _ ≤ p/r * (p*r) := mul_le_mul_of_nonneg_left hh (div_pos hp hr).le
    _ = _ := by field_simp

lemma continuous_gain {u : ℝ → ℝ} (hp : 0 ≤ p) (hu : Continuous u)
    (h : ∀ x, 0 < p → 0 < u x) : Continuous (fun x => logGain p (u x)) := by
  rcases hp.eq_or_lt with h0|hp
  · simp [logGain,←h0,continuous_const]
  simp only [logGain,ite_eq_right hp.ne']
  exact (((hu.div_const p).log fun x => (div_pos (h x hp) hp).ne').neg.div_const 2)

lemma continuous_atom {u : ℝ → ℝ} (hp : 0 ≤ p) (hu : Continuous u)
    (h : ∀ x, 0 < p → 0 < u x) : Continuous (fun x => atom p (u x)) :=
  (continuous_const.mul ((continuous_gain hp hu h).mul continuous_const)).add
    (hu.sub continuous_const)

variable {ι : Type*} [Fintype ι]

/-- Fields of `Laws` for the companion construction: `p0`, `p1`, `q0`, `q1`, `cont`. -/
structure Laws (p : ι → ℝ) (q : ι → ℝ → ℝ) : Prop where
  /-- `Laws.p0` has type `∀ i, 0 ≤ p i`. -/
  p0 : ∀ i, 0 ≤ p i
  /-- `Laws.p1` has type `∑ i, p i = 1`. -/
  p1 : ∑ i, p i = 1
  /-- `Laws.q0` has type `∀ i x, 0 ≤ q i x`. -/
  q0 : ∀ i x, 0 ≤ q i x
  /-- `Laws.q1` has type `∀ x, ∑ i, q i x = 1`. -/
  q1 : ∀ x, ∑ i, q i x = 1
  /-- `Laws.cont` has type `∀ i, Continuous (q i)`. -/
  cont : ∀ i, Continuous (q i)

/-- `entropy` is given by `∑ i, extAtom (p i) (q i)`. -/
def entropy (p q : ι → ℝ) : ENNReal := ∑ i, extAtom (p i) (q i)

variable {p : ι → ℝ} {q : ι → ℝ → ℝ} {f : ι → ℂ → ℂ} {E : ℝ}

lemma sum_norm_bound (L : Laws p q)
    (h : ∀ i x, ‖f i (edge x)‖ ^ 2 ≤ p i * q i x) (x : ℝ) :
    ∑ i, ‖f i (edge x)‖ ≤ 1 := by
  have hh (i : ι) : 2 * ‖f i (edge x)‖ ≤ p i + q i x := by
    nlinarith [h i x, L.p0 i, L.q0 i x, sq_nonneg (p i - q i x)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,L.p1,L.q1] at hsum
  linarith

/-- `approxAtom` is given by `atom p (q+ε*p)`. -/
def approxAtom (p q ε : ℝ) := atom p (q+ε*p)

theorem entropy_interval (L : Laws p q) (R : Readout f p E)
    (h : ∀ i x, ‖f i (edge x)‖ ^ 2 ≤ p i * q i x)
    {a b : ℝ} (hab : a < b) (hε : 0 < ε) :
    (∫ x in a..b, ∑ i, approxAtom (p i) (q i x) ε) ≤ 2*π*E + (b-a)*ε := by
  let r (i : ι) (x : ℝ) := q i x + ε*p i
  let g (i : ι) (x : ℝ) := logGain (p i) (r i x)
  have hr (i : ι) (x : ℝ) (hp : 0 < p i) : 0 < r i x :=
    add_pos_of_nonneg_of_pos (L.q0 i x) (mul_pos hε hp)
  have hg (i : ι) : Continuous (g i) := continuous_gain (L.p0 i)
    ((L.cont i).add continuous_const) (hr i)
  have hin : ∀ x ∈ Ioo a b, ∑ i, Real.exp (g i x) * ‖f i (edge x)‖ ≤ 1 := by
    intro x _
    refine le_trans (Finset.sum_le_sum ?_) L.p1.le
    intro i _
    exact gain_le (L.p0 i) (le_add_of_nonneg_right (mul_nonneg hε.le (L.p0 i))) (hr i x) (h i x)
  have hh := support_continuous R L.p0 L.p1 hab hg (sum_norm_bound L h) hin
  have hhg : Continuous (fun x => 2 * ∑ i, g i x * p i) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => (hg i).mul continuous_const)
  have eq (x : ℝ) : (∑ i, approxAtom (p i) (q i x) ε) = 2*(∑ i, g i x * p i) + ε := by
    change ∑ i, (2 * (g i x * p i) + (q i x + ε*p i - p i)) = _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_sub_distrib,
        Finset.sum_add_distrib,← Finset.mul_sum,L.p1,L.q1]
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_add (hhg.intervalIntegrable a b)
        (continuous_const.intervalIntegrable a b),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul]
  linarith only [hh]

lemma approx_nonneg (hp : 0 ≤ d) {t : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    0 ≤ approxAtom d t ε :=
  atom_nonneg hp (add_nonneg ht (mul_nonneg hε.le hp)) fun hd =>
    add_pos_of_nonneg_of_pos ht (mul_pos hε hd)

lemma approx_continuous (L : Laws p q) (hε : 0 < ε) (i : ι) :
    Continuous (fun x => approxAtom (p i) (q i x) ε) :=
  continuous_atom (L.p0 i) ((L.cont i).add continuous_const) fun x hp =>
    add_pos_of_nonneg_of_pos (L.q0 i x) (mul_pos hε hp)

lemma approx_limit {t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (approxAtom d t ε))
      (𝓝[>] 0) (𝓝 (extAtom d t)) := by
  rcases hd.eq_or_lt with h0|hd
  · subst d
    simp [approxAtom,atom,extAtom]
  rcases ht.eq_or_lt with h0|ht
  · subst t
    rw [extAtom,ite_eq_left ⟨hd,rfl⟩]
    have hn := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hc : Tendsto (fun ε : ℝ => ε*d - d) (𝓝[>] 0) (𝓝 (0*d - d)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const d)).sub_const d
    have hh := ENNReal.tendsto_ofReal_atTop.comp ((hn.atTop_mul_const hd).atTop_add hc)
    refine hh.congr (fun ε => ?_)
    simp only [Function.comp_apply,approxAtom,atom,logGain,ite_eq_right hd.ne',zero_add,
      mul_div_cancel_right₀ _ hd.ne']
    congr 1
    ring
  · rw [extAtom,ite_eq_right (fun h => ht.ne' h.2)]
    have hu : ContinuousAt (fun ε : ℝ => approxAtom d t ε) 0 := by
      simp only [approxAtom,atom,logGain,ite_eq_right hd.ne']
      have hh : ContinuousAt (fun ε : ℝ => Real.log ((t+ε*d)/d)) 0 := by
        apply ContinuousAt.log (by fun_prop)
        simpa using (div_pos ht hd).ne'
      fun_prop
    have lim := ((ENNReal.continuous_ofReal.continuousAt).comp hu).continuousWithinAt
      (s := Ioi 0)
    simpa only [ContinuousWithinAt,Function.comp_def,approxAtom,zero_mul,add_zero] using lim

private def radius (n : ℕ) : ℝ := ↑n + 1
private def damping (n : ℕ) : ℝ := 1 / (radius n)^2

private lemma radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

private lemma damping_pos (n : ℕ) : 0 < damping n := by
  have h := radius_pos n
  unfold damping
  positivity

private lemma damping_limit : Tendsto damping atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,Eventually.of_forall damping_pos⟩
  unfold damping
  simpa [radius,div_pow] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2

private def cut (p : ι → ℝ) (q : ι → ℝ → ℝ) (n : ℕ) : ℝ → ENNReal :=
  (Ioc (-(radius n)) (radius n)).indicator
    (fun x => ENNReal.ofReal (∑ i, approxAtom (p i) (q i x) (damping n)))

lemma cut_tendsto (L : Laws p q) (x : ℝ) :
    Tendsto (fun n : ℕ =>
      (Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator
        (fun t => ENNReal.ofReal (∑ i, approxAtom (p i) (q i t) (1 / ((n : ℝ) + 1) ^ 2))) x)
      atTop (𝓝 (entropy p (fun i => q i x))) := by
  change Tendsto (fun n => cut p q n x) atTop (𝓝 (entropy p (fun i => q i x)))
  have hl := tendsto_finsetSum Finset.univ (fun i _ =>
      (approx_limit (L.p0 i) (L.q0 i x)).comp damping_limit)
  refine hl.congr' ?_
  have ht : Tendsto radius atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := 1))
  filter_upwards [ht.eventually (eventually_gt_atTop |x|)] with n hn
  have hx : x ∈ Ioc (-radius n) (radius n) := ⟨(abs_lt.mp hn).1,(abs_lt.mp hn).2.le⟩
  rw [cut,indicator_of_mem hx, ENNReal.ofReal_sum_of_nonneg
        (fun i _ => approx_nonneg (L.p0 i) (L.q0 i x) (damping_pos n))]
  rfl

private lemma cut_integral (L : Laws p q) (R : Readout f p E)
    (h : ∀ i x, ‖f i (edge x)‖ ^ 2 ≤ p i * q i x) (n : ℕ) :
    (∫⁻ x, cut p q n x) ≤ ENNReal.ofReal (2*π*E + 2*(1/(↑n+1))) := by
  have hh := radius_pos n
  have hlt : -radius n < radius n := by linarith
  have hc : Continuous (fun x => ∑ i, approxAtom (p i) (q i x) (damping n)) :=
    continuous_finsetSum _ fun i _ => approx_continuous L (damping_pos n) i
  have hnn (x : ℝ) : 0 ≤ ∑ i, approxAtom (p i) (q i x) (damping n) :=
    Finset.sum_nonneg (fun i _ => approx_nonneg (L.p0 i) (L.q0 i x) (damping_pos n))
  unfold cut
  rw [lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      hc.integrableOn_Ioc (Eventually.of_forall hnn),
      ← intervalIntegral.integral_of_le hlt.le]
  apply ENNReal.ofReal_le_ofReal
  refine (entropy_interval L R h hlt (damping_pos n)).trans (le_of_eq ?_)
  change _ = 2*π*E + 2*(1/radius n)
  unfold damping
  field_simp
  ring

/-- Frequency integral of the extended relative entropy. The bound covers
zeros, arbitrary finite alphabets, and the full continuous axis. -/
theorem entropy_integral (L : Laws p q) (R : Readout f p E)
    (h : ∀ i x, ‖f i (edge x)‖ ^ 2 ≤ p i * q i x) :
    (∫⁻ x : ℝ, entropy p (fun i => q i x)) ≤ ENNReal.ofReal (2*π*E) := by
  have hm (n : ℕ) : Measurable (cut p q n) := by
    have hc := continuous_finsetSum Finset.univ fun i _ =>
      approx_continuous L (damping_pos n) i
    exact (ENNReal.continuous_ofReal.comp hc).measurable.indicator measurableSet_Ioc
  have hr := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have hl : Tendsto (fun n : ℕ => ENNReal.ofReal (2*π*E + 2*(1/(↑n+1)))) atTop
      (𝓝 (ENNReal.ofReal (2*π*E))) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
      (hr.const_add (2*π*E))
  calc
    _ = ∫⁻ x : ℝ, liminf (fun n => cut p q n x) atTop :=
      lintegral_congr (fun x => (cut_tendsto L x).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x : ℝ, cut p q n x) atTop := lintegral_liminf_le hm
    _ ≤ _ := hl.liminf_eq ▸ liminf_le_liminf (Eventually.of_forall (cut_integral L R h))

end QuantumLearning.Band
end

end Papers.quantum_learning_and_measurement
