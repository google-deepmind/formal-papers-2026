/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Basic.ENNReal.Real

/-! # Measurement precision for polynomial minimax prediction

The rates use the per-coordinate measurement variance at the training and test
features. The two equivalences characterize preservation of the clean rate
relative to the noisy-feature and clean-feature oracles, respectively.
-/

@[expose] public section

open Filter Asymptotics
open scoped NNReal ENNReal

namespace Papers.arxiv_2612_42617

/-- Eventual finite upper and positive lower rate bounds on an extended
nonnegative risk transfer to a two-sided asymptotic comparison in the reals. -/
theorem isTheta_toReal_of_eventually_ofReal_bounds (Q : ℕ → ℝ≥0∞) (v : ℕ → ℝ)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (hv : ∀ n, 0 ≤ v n)
    (h : ∀ᶠ n in atTop, ENNReal.ofReal m * ENNReal.ofReal (v n) ≤ Q n ∧
      Q n ≤ ENNReal.ofReal M * ENNReal.ofReal (v n)) :
    (fun n => (Q n).toReal) =Θ[atTop] v := by
  have hb : ∀ᶠ n in atTop, m*v n ≤ (Q n).toReal ∧ (Q n).toReal ≤ M*v n := by
    filter_upwards [h] with n hn
    rw [← ENNReal.ofReal_mul hm.le, ← ENNReal.ofReal_mul hM.le] at hn
    have hQ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn.2
    constructor
    · simpa only [ENNReal.toReal_ofReal (mul_nonneg hm.le (hv n))] using
        ENNReal.toReal_mono hQ hn.1
    · simpa only [ENNReal.toReal_ofReal (mul_nonneg hM.le (hv n))] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.2
  constructor
  · refine isBigO_iff.mpr ⟨M, ?_⟩
    filter_upwards [hb] with n hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg (hv n)] using hn.2
  · refine isBigO_iff.mpr ⟨m⁻¹, ?_⟩
    filter_upwards [hb] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hv n),
      abs_of_nonneg ENNReal.toReal_nonneg,
      ← div_eq_inv_mul, le_div_iff₀ hm]
    simpa only [mul_comm] using hn.1

/-- Two-sided finite bounds transfer to an asymptotic equivalence whenever
the comparison rate is eventually nonnegative. -/
theorem isTheta_toReal_of_eventual_risk_bounds (Q : ℕ → ℝ≥0∞) (v : ℕ → ℝ) {l u : ℝ}
    (hl : 0 < l) (hu : 0 < u) (hpos : ∀ᶠ n in atTop, 0 ≤ v n)
    (h : ∀ᶠ n in atTop, ENNReal.ofReal (l * v n) ≤ Q n ∧ Q n ≤ ENNReal.ofReal (u * v n)) :
    (fun n => (Q n).toReal) =Θ[atTop] v := by
  let w := fun n => max 0 (v n)
  have heq : w =ᶠ[atTop] v := hpos.mono (fun _ hn => max_eq_right hn)
  apply IsTheta.trans_eventuallyEq _ heq
  apply isTheta_toReal_of_eventually_ofReal_bounds Q w hl hu (fun _ => le_max_left ..)
  filter_upwards [heq,h] with n hn hb
  simpa only [hn,← ENNReal.ofReal_mul hl.le,← ENNReal.ofReal_mul hu.le] using hb

/-- Transfer measurement thresholds from a rate calculation to an actual oracle risk.
The lower bound for learning can require an alignment condition. The clean
comparison uses its own two-sided bound. -/
theorem precision_of_oracle_risk_bounds {Q T : ℕ → ℝ≥0∞} {x c v : ℕ → ℝ}
    {l u : ℝ} {aligned : ℕ → Prop} {small : Prop} (hl : 0 < l) (hu : 0 < u)
    (hx : ∀ n, 0 ≤ x n) (hc : ∀ n, 0 ≤ c n) (hv : ∀ᶠ n in atTop, 0 ≤ v n)
    (hscale : v =O[atTop] x ↔ small)
    (hb : ∀ᶠ n in atTop, (aligned n → ENNReal.ofReal (l * v n) ≤ Q n) ∧
      Q n ≤ ENNReal.ofReal (u * v n) ∧ ENNReal.ofReal (l * (x n + c n)) ≤ T n ∧
      T n ≤ ENNReal.ofReal (u * (x n + c n))) :
    (small → (fun n => (Q n).toReal) =O[atTop] x) ∧
    ((∀ᶠ n in atTop, aligned n) → ((fun n => (Q n).toReal) =O[atTop] x ↔ small)) ∧
    ((fun n => (T n).toReal) =O[atTop] x ↔ c =O[atTop] x) := by
  have hupp : (fun n => (Q n).toReal) =O[atTop] v := by
    refine isBigO_iff.mpr ⟨u,?_⟩
    filter_upwards [hb,hv] with n hn hvn
    simpa only [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hvn,
      ENNReal.toReal_ofReal (mul_nonneg hu.le hvn)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.2.1
  have ht := isTheta_toReal_of_eventual_risk_bounds T (fun n => x n+c n) hl hu
    (.of_forall fun n => add_nonneg (hx n) (hc n)) (hb.mono fun _ h => h.2.2)
  refine ⟨fun h => hupp.trans (hscale.mpr h), ?_, ht.isBigO_congr_left.trans ?_⟩
  · intro hal
    have hq := isTheta_toReal_of_eventual_risk_bounds Q v hl hu hv
      ((hb.and hal).mono fun _ ⟨h,ha⟩ => ⟨h.1 ha,h.2.1⟩)
    exact hq.isBigO_congr_left.trans hscale
  · have base := isBigO_refl x atTop
    exact ⟨fun h => by simpa using h.sub base, fun h => base.add h⟩

/-- A learning profile with an additive positive power of the measurement
variance preserves its clean order exactly at the inverse-power precision. -/
theorem learning_precision_of_add_rpow (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n)
    (c : ℕ → ℝ≥0) {q : ℝ} (hq : 0 < q) :
    ((fun n => x n + (c n:ℝ)^q) =O[atTop] x) ↔
      (fun n => (c n:ℝ)) =O[atTop] (fun n => (x n)^q⁻¹) := by
  have hbase := isBigO_refl x atTop
  constructor
  · intro hsum
    have hpow : (fun n => (c n:ℝ)^q) =O[atTop] x := by simpa using hsum.sub hbase
    simpa only [Real.rpow_rpow_inv (c _).coe_nonneg hq.ne'] using
      hpow.rpow (inv_pos.mpr hq).le (Eventually.of_forall hx)
  · intro hc
    apply hbase.add
    simpa only [Real.rpow_inv_rpow (hx _) hq.ne'] using
      hc.rpow hq.le (Eventually.of_forall (fun n => Real.rpow_nonneg (hx n) q⁻¹))

/-- For the polynomial minimax learning and total excess rates, these are the
necessary and sufficient measurement precision conditions for preserving the
clean statistical order. The argument includes zero measurement variance. -/
theorem polynomial_minimax_precision_thresholds {a ν : ℝ} (hν : 1 ≤ ν)
    (c : ℕ → ℝ≥0) :
    let α := a*ν/(a*ν+1)
    let q := min ν 2
    let x := fun n : ℕ => (n : ℝ)^(-α)
    ((fun n => x n + (c n : ℝ)^q) =O[atTop] x ↔
      (fun n => (c n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^(-(α/q)))) ∧
    ((fun n => x n + (c n : ℝ)) =O[atTop] x ↔
      (fun n => (c n : ℝ)) =O[atTop] x) := by
  intro α q x
  have hq : 0 < q := lt_min (zero_lt_one.trans_le hν) (by norm_num)
  have hx (n) : 0 ≤ x n := by dsimp [x]; positivity
  have hroot (n : ℕ) : x n ^ q⁻¹ = (n : ℝ)^(-(α/q)) := by
    rw [show x n = (n : ℝ)^(-α) from rfl, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1; ring
  refine ⟨by simpa only [hroot] using learning_precision_of_add_rpow x hx c hq,?_⟩
  have hbase := isBigO_refl x atTop
  exact ⟨fun h => by simpa using h.sub hbase, fun h => hbase.add h⟩

/-- The unified learning precision exponent in the three cases displayed in the paper. -/
theorem polynomial_learning_precision_exponent {a ν : ℝ} (ha : 1 < a) (hν : 1 ≤ ν) :
    let e := (a*ν/(a*ν+1))/min ν 2
    (ν < 2 → e = a/(a*ν+1)) ∧
    (ν = 2 → e = a/(2*a+1)) ∧
    (2 < ν → e = a*ν/(2*(a*ν+1))) := by
  intro e
  have hν₀ := zero_lt_one.trans_le hν
  have hden : 0 < a*ν+1 := by positivity
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · dsimp only [e]
    rw [min_eq_left h.le]
    field_simp
  · subst ν
    dsimp only [e]
    rw [min_self]; ring
  · dsimp only [e]
    rw [min_eq_right h.le, div_div, mul_comm (a*ν+1)]

end Papers.arxiv_2612_42617
