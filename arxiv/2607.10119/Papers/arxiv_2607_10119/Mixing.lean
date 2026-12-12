module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import CslibFrontier.Probability.MarkovChain.Mixing
public import Papers.arxiv_2607_10119.Coloring
import Papers.arxiv_2607_10119.ConcentrationEntropy
public import Papers.arxiv_2607_10119.EntropyWSK

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixing from contraction of finite entropy

An entropy contraction for a symmetric discrete chain gives a bound at every
integer time, with a point-mass initial entropy equal to the log of the number
of states.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal
open Cslib.Probability (MarkovChain)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

variable {Ω : Type*} [Fintype Ω]

/-- The first time at which the worst-case total variation distance is strictly below
the prescribed threshold, with value `⊤` if the chain never reaches that threshold. -/
@[expose] noncomputable def strictMixingTime (P : MarkovChain Ω) (π : PMF Ω) (ε : ℝ) : ℕ∞ :=
  open Classical in
  if h : ∃ t, P.distToStationary π t < ε then (Nat.find h : ℕ∞) else ⊤

theorem strictMixingTime_le_of_distToStationary_lt (P : MarkovChain Ω) (π : PMF Ω)
    {ε : ℝ} {t : ℕ} (ht : P.distToStationary π t < ε) : strictMixingTime P π ε ≤ t := by
  classical
  rw [strictMixingTime, dite_eq_left ⟨t, ht⟩]
  exact ENat.natCast_le_natCast.mpr (Nat.find_min' _ ht)

/-- The time to reach a weak threshold is at most the time to reach the strict threshold. -/
theorem mixingTime_le_strictMixingTime (P : MarkovChain Ω) (π : PMF Ω) (ε : ℝ) :
    P.mixingTime π ε ≤ strictMixingTime P π ε := by
  classical
  unfold strictMixingTime
  split_ifs with h
  · exact P.mixingTime_le_of_distToStationary_le (Nat.find_spec h).le
  · exact le_top

variable [Nonempty Ω]

/-- The density of a finite probability law relative to the uniform law. -/
@[expose] noncomputable def uniformDensity (ν : PMF Ω) (x : Ω) : ℝ :=
  (Fintype.card Ω : ℝ) * (ν x).toReal

/-- Multiplying by the uniform mass recovers the probability of each state. -/
theorem uniformDensity_spec (ν : PMF Ω) (x : Ω) :
    (ν x).toReal = (uniformOfFintype Ω x).toReal * uniformDensity ν x := by
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [uniformDensity, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

omit [Nonempty Ω] in
/-- The density is nonnegative at every state. -/
theorem uniformDensity_nonneg (ν : PMF Ω) (x : Ω) : 0 ≤ uniformDensity ν x :=
  mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg

private theorem uniformDensity_expectation (ν : PMF Ω) :
    expectation (uniformOfFintype Ω) (uniformDensity ν) = 1 := by
  simp only [expectation, ← uniformDensity_spec, sum_pmf_toReal]

/-- The entropy of the point mass at any initial state. -/
theorem entropy_uniformDensity_pure (x : Ω) :
    entropy (uniformOfFintype Ω) (uniformDensity (PMF.pure x)) =
      Real.log (Fintype.card Ω) := by
  classical
  rw [entropy, uniformDensity_expectation, Real.log_one, mul_zero, sub_zero]
  simp only [expectation, ← mul_assoc, ← uniformDensity_spec, PMF.pure_apply]
  rw [Finset.sum_eq_single x]
  · simp [uniformDensity]
  · intro y _ hy
    simp only [ite_eq_right hy, ENNReal.toReal_zero, zero_mul]
  · simp

omit [Nonempty Ω] in
/-- In a symmetric chain, evolving a law applies the transition operator to
its density relative to the uniform law. -/
theorem uniformDensity_bind (P : MarkovChain Ω) (ν : PMF Ω)
    (hsym : ∀ x y, P x y = P y x) (x : Ω) :
    uniformDensity (ν.bind P) x = expectation (P x) (uniformDensity ν) := by
  rw [uniformDensity, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun y _ ↦ ENNReal.mul_ne_top (ν.apply_ne_top y) ((P y).apply_ne_top x)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [hsym y x, ENNReal.toReal_mul, uniformDensity]
  ring

/-- Iterating a one-step entropy contraction gives an exponential bound from
every initial state. -/
theorem entropy_markovChain_pow_le (P : MarkovChain Ω) (rate : ℝ)
    (hstep : ∀ ν, entropy (uniformOfFintype Ω) (uniformDensity (ν.bind P)) ≤
      (1 - rate) * entropy (uniformOfFintype Ω) (uniformDensity ν))
    (x : Ω) (t : ℕ) :
    entropy (uniformOfFintype Ω) (uniformDensity ((P ^ t) x)) ≤
      Real.exp (-(t : ℝ) * rate) * Real.log (Fintype.card Ω) := by
  induction t with
  | zero =>
    simp [entropy_uniformDensity_pure]
  | succ t ih =>
    let E := entropy (uniformOfFintype Ω) (uniformDensity ((P ^ t) x))
    have hE : 0 ≤ E := entropy_nonneg _ (uniformDensity_nonneg _)
    calc
      _ ≤ (1 - rate) * E := by rw [MarkovChain.pow_succ_apply]; exact hstep _
      _ ≤ Real.exp (-rate) * E := mul_le_mul_of_nonneg_right
        (by simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-rate)) hE
      _ ≤ Real.exp (-rate) * (Real.exp (-(t : ℝ) * rate) * Real.log (Fintype.card Ω)) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add, Nat.cast_succ]
        congr 2
        ring

private theorem distToStationary_le_of_entropy_contraction (P : MarkovChain Ω)
    (rate scale factor ε : ℝ) (hfactor : 0 < factor) (hε : 0 ≤ ε)
    (hbudget : factor⁻¹ ≤ 2 * ε ^ 2)
    (hrate : 0 < rate) (hscale : 0 < scale) (hstart : Real.log (Fintype.card Ω) ≤ scale)
    (hstep : ∀ ν, entropy (uniformOfFintype Ω) (uniformDensity (ν.bind P)) ≤
      (1 - rate) * entropy (uniformOfFintype Ω) (uniformDensity ν)) :
    P.distToStationary (uniformOfFintype Ω) (Nat.ceil (Real.log (factor * scale) / rate)) ≤ ε := by
  let t := Nat.ceil (Real.log (factor * scale) / rate)
  apply P.distToStationary_le _ _ hε
  have ht : Real.log (factor * scale) ≤ (t : ℝ) * rate :=
    (div_le_iff₀ hrate).mp (Nat.le_ceil _)
  have hexp : Real.exp (-(t : ℝ) * rate) ≤ (factor * scale)⁻¹ := by
    rw [← Real.exp_log (mul_pos hfactor hscale), ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    linarith
  intro x
  let ν := (P ^ t) x
  let μ := uniformOfFintype Ω
  have hEntropy : entropy μ (uniformDensity ν) ≤ factor⁻¹ := calc
    _ ≤ Real.exp (-(t : ℝ) * rate) * Real.log (Fintype.card Ω) :=
      entropy_markovChain_pow_le P rate hstep x t
    _ ≤ Real.exp (-(t : ℝ) * rate) * scale :=
      mul_le_mul_of_nonneg_left hstart (Real.exp_pos _).le
    _ ≤ (factor * scale)⁻¹ * scale := mul_le_mul_of_nonneg_right hexp hscale.le
    _ = _ := by field_simp [hfactor.ne', hscale.ne']
  have hTV := (two_mul_totalVariation_sq_le_entropy μ ν (uniformDensity ν)
    (uniformDensity_spec ν)).trans hEntropy
  change totalVariation ν μ ≤ ε
  by_contra! h
  have hsq := mul_self_lt_mul_self hε h
  nlinarith [hTV.trans hbudget]

/-- The uniform stationary law is within total variation `1/4` by the
ceiling of `log (8 * scale) / rate`, for any positive upper bound `scale`
on the point-mass entropy. -/
theorem mixingTime_le_of_entropy_contraction (P : MarkovChain Ω)
    (hπ : P.IsStationary (uniformOfFintype Ω)) (rate scale : ℝ)
    (hrate : 0 < rate) (hscale : 0 < scale) (hstart : Real.log (Fintype.card Ω) ≤ scale)
    (hstep : ∀ ν, entropy (uniformOfFintype Ω) (uniformDensity (ν.bind P)) ≤
      (1 - rate) * entropy (uniformOfFintype Ω) (uniformDensity ν)) :
    P.mixingTime (uniformOfFintype Ω) (1 / 4) ≤
      (Nat.ceil (Real.log (8 * scale) / rate) : ℕ∞) :=
  (hπ.mixingTime_le_iff _ _).mpr
    (distToStationary_le_of_entropy_contraction P rate scale 8 (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) hrate hscale hstart hstep)

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] {G : SimpleGraph V}

/-- The WSK kernel as a discrete Markov chain, so its powers are the
multi-step transition laws. -/
@[expose] noncomputable def wskMarkovChain (G : SimpleGraph V) (hq : 2 ≤ Fintype.card C) :
    MarkovChain (G.Coloring C) :=
  ⟨wskKernel hq⟩

/-- The uniform coloring distribution is stationary for WSK. -/
theorem wskMarkovChain_stationary [Nonempty (G.Coloring C)] (hq : 2 ≤ Fintype.card C) :
    (wskMarkovChain G hq).IsStationary (uniformOfFintype (G.Coloring C)) :=
  uniformOfFintype_bind_wskKernel hq

omit [DecidableEq C] in
private theorem log_card_colorings_le [Nonempty (G.Coloring C)] :
    Real.log (Fintype.card (G.Coloring C) : ℝ) ≤
      Fintype.card V * Real.log (Fintype.card C : ℝ) := by
  classical
  have hbound := Fintype.card_le_of_injective
    (fun x : G.Coloring C ↦ (x : V → C)) RelHom.coe_fn_injective
  rw [Fintype.card_fun] at hbound
  rw [← Real.log_pow]
  apply Real.log_le_log
  · exact_mod_cast Fintype.card_pos
  · exact_mod_cast hbound

private theorem wsk_distToStationary_le_of_acte [Nonempty (G.Coloring C)]
    (hq : 3 ≤ Fintype.card C) {K factor ε : ℝ} (hfactor : 0 < factor) (hε : 0 ≤ ε)
    (hbudget : factor⁻¹ ≤ 2 * ε ^ 2)
    (hACTE : ACTE (uniformOfFintype (G.Coloring C)) (fun x v ↦ x v) K) :
    (wskMarkovChain G (by omega : 2 ≤ Fintype.card C)).distToStationary
        (uniformOfFintype (G.Coloring C))
        (Nat.ceil (Real.log (factor * (max 1 (Fintype.card V) : ℝ) * Real.log (Fintype.card C)) /
          (2 / (K * (Fintype.card C : ℝ) * ((Fintype.card C : ℝ) - 1))))) ≤ ε := by
  have hpair : 2 ≤ Fintype.card C := by omega
  let P := wskMarkovChain G hpair
  let rate := 2 / (K * (Fintype.card C : ℝ) * ((Fintype.card C : ℝ) - 1))
  let scale := (max 1 (Fintype.card V) : ℝ) * Real.log (Fintype.card C)
  have hK := hACTE.1
  have hq' : (1 : ℝ) < Fintype.card C := by
    exact_mod_cast (show 1 < Fintype.card C by omega)
  have hlog := Real.log_pos hq'
  have hscale : 0 < scale := mul_pos (by exact_mod_cast (show 0 < max 1 (Fintype.card V) by omega))
    hlog
  have hrate : 0 < rate := by dsimp [rate]; positivity
  have hstart : Real.log (Fintype.card (G.Coloring C)) ≤ scale :=
    log_card_colorings_le.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_max_right 1 (Fintype.card V)) hlog.le)
  have hstep (ν : PMF (G.Coloring C)) :
      entropy (uniformOfFintype (G.Coloring C)) (uniformDensity (ν.bind P)) ≤
        (1 - rate) * entropy (uniformOfFintype (G.Coloring C)) (uniformDensity ν) := by
    have h := wsk_entropy_contraction_of_acte hq hACTE _ (uniformDensity_nonneg ν)
    have hDensity : uniformDensity (ν.bind P) =
        fun x ↦ expectation (wskKernel hpair x) (uniformDensity ν) :=
      funext (uniformDensity_bind P ν (wskKernel_symmetric hpair))
    rw [hDensity]
    exact h
  have hMix := distToStationary_le_of_entropy_contraction P rate scale factor ε
    hfactor hε hbudget hrate hscale hstart hstep
  simpa only [P, rate, scale, mul_assoc] using hMix

/-- The WSK mixing-time bound for the weak total variation threshold `1/4`. -/
theorem wsk_mixingTime_le [Nonempty (G.Coloring C)] (hq : 3 ≤ Fintype.card C) {K : ℝ}
    (hACTE : ACTE (uniformOfFintype (G.Coloring C)) (fun x v ↦ x v) K) :
    (wskMarkovChain G (by omega : 2 ≤ Fintype.card C)).mixingTime
        (uniformOfFintype (G.Coloring C)) (1 / 4) ≤
      (Nat.ceil (Real.log (8 * (max 1 (Fintype.card V) : ℝ) * Real.log (Fintype.card C)) /
        (2 / (K * (Fintype.card C : ℝ) * ((Fintype.card C : ℝ) - 1)))) : ℕ∞) :=
  ((wskMarkovChain_stationary (G := G) (C := C) (by omega)).mixingTime_le_iff _ _).mpr
    (wsk_distToStationary_le_of_acte hq (by norm_num) (by norm_num) (by norm_num) hACTE)

/-- Theorem 1.3. WSK reaches the strict total variation threshold from Section 2.3
within an explicit bound with logarithmic dependence on the vertex count. -/
theorem wsk_strictMixingTime_le [Nonempty (G.Coloring C)] (hq : 3 ≤ Fintype.card C) {K : ℝ}
    (hACTE : ACTE (uniformOfFintype (G.Coloring C)) (fun x v ↦ x v) K) :
    strictMixingTime (wskMarkovChain G (by omega : 2 ≤ Fintype.card C))
        (uniformOfFintype (G.Coloring C)) (1 / 4) ≤
      (Nat.ceil (Real.log (16 * (max 1 (Fintype.card V) : ℝ) * Real.log (Fintype.card C)) /
        (2 / (K * (Fintype.card C : ℝ) * ((Fintype.card C : ℝ) - 1)))) : ℕ∞) := by
  apply strictMixingTime_le_of_distToStationary_lt
  have h := wsk_distToStationary_le_of_acte hq (factor := 16) (ε := 3 / 16)
    (by norm_num) (by norm_num) (by norm_num) hACTE
  exact h.trans_lt (by norm_num)

end

end Papers.arxiv_2607_10119
