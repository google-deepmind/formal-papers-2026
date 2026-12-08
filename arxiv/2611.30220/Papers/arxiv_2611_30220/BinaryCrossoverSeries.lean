/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.BinaryCrossoverConvex
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import all Papers.arxiv_2611_30220.BinaryCrossoverConvex
import all Papers.arxiv_2611_30220.CounterexampleIntegral

import all Papers.arxiv_2611_30220.SubentropyIntegral

/-! The power series for binary conditional subentropy in the squared overlap. -/
public section
noncomputable section
open MeasureTheory Set
namespace Papers.arxiv_2611_30220.BinaryCrossover
open Papers.arxiv_2611_30220.SmallOverlap
open Papers.arxiv_2611_30220.QuantumCounterexample (Evaluates eval_add eval_scale)
open Papers.arxiv_2611_30220.Representations (inverse_power)

private def term (u : ℝ) (n : ℕ) (t : ℝ) :=
  u^(n+1) * (1/2 : ℝ)^(2*n+2) * (t^2 / (t+1/2)^(2*n+4))

private def coefficient (u : ℝ) (n : ℕ) :=
  u^(n+1) / (2*((n:ℝ)+1)*(4*((n:ℝ)+1)^2-1))

private theorem integral_term (u : ℝ) (n : ℕ) :
    Evaluates (term u n) (coefficient u n) := by
  let a : ℝ := 1/2
  have ev (j : ℕ) : Evaluates (fun t : ℝ ↦ 1/(t+a)^(j+2)) (1/(((j:ℝ)+1)*a^(j+1))) :=
    inverse_power a (by norm_num [a]) j
  have I := eval_scale (u^(n+1)*a^(2*n+2))
    (eval_add (eval_add (ev (2*n)) (eval_scale (-1) (ev (2*n+1))))
      (eval_scale (1/4) (ev (2*n+2))))
  have E (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : term u n t =
      u^(n+1)*a^(2*n+2)*((1/(t+a)^(2*n+2) + -1*(1/(t+a)^(2*n+1+2))) +
        (1/4)*(1/(t+a)^(2*n+2+2))) := by
    change u^(n+1)*a^(2*n+2)*(t^2/(t+a)^(2*n+4)) = _
    congr 1
    have hr : 0 < t+a := by dsimp [a]; linarith [ht.out]
    rw [show 2*n+1+2 = 2*n+3 by omega, show 2*n+2+2 = 2*n+4 by omega]
    simp only [pow_add]
    field_simp [hr.ne']
    dsimp [a]
    ring
  refine ⟨I.1.congr_fun (fun t ht ↦ (E t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi E, I.2]
  unfold coefficient
  push_cast
  rw [show 2*n+1+1 = 2*n+2 by omega, show 2*n+2+1 = 2*n+3 by omega]
  simp only [pow_add]
  have hp : 0 < a^(2*n) := by dsimp [a]; positivity
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have h₁ : 0 < 2*(n:ℝ)+1 := by positivity
  have h₂ : 0 < 2*(n:ℝ)+1+1 := by positivity
  have h₃ : 0 < 2*(n:ℝ)+2+1 := by positivity
  have h₄ : 0 < 4*((n:ℝ)+1)^2-1 := by nlinarith [sq_nonneg (n:ℝ)]
  have ha : a ≠ 0 := by norm_num [a]
  field_simp [hp.ne',ha,h₁.ne',h₂.ne',h₃.ne',h₄.ne']
  dsimp [a]
  ring

private theorem sum_term {u t : ℝ} (hu : u ∈ Ico 0 1) (ht : 0 < t) :
    (∑' n : ℕ, term u n t) = integrand u t := by
  let r := t + 1/2
  let x := u / (4*r^2)
  have hr : 0 < r := by dsimp [r]; linarith
  have hden : 1 ≤ 4*r^2 := by dsimp [r]; nlinarith [sq_nonneg t]
  have hx : 0 ≤ x := div_nonneg hu.1 (by positivity)
  have hx1 : x < 1 := (div_le_self hu.1 hden).trans_lt hu.2
  have ht' (n : ℕ) : term u n t = (t^2/r^2*x)*x^n := by
    change u^(n+1)*(1/2:ℝ)^(2*n+2)*(t^2/r^(2*n+4)) = _
    rw [show 2*n+2 = 2*(n+1) by omega, show 2*n+4 = 2+2*(n+1) by omega,
      pow_mul, pow_add r, pow_mul]
    rw [show (t^2/r^2*x)*x^n = t^2/r^2*x^(n+1) by rw [pow_succ]; ring]
    rw [show x = (u*(1/2)^2)/r^2 by dsimp [x]; field_simp [hr.ne']; ring]
    simp only [div_pow, mul_pow]
    field_simp [hr.ne']
  rw [tsum_congr ht', tsum_mul_left, (hasSum_geometric_of_lt_one hx hx1).tsum_eq,
    gap_formula ht hu.1]
  change t^2/r^2*x*(1-x)⁻¹ = t^2*((r^2-u/4)⁻¹-(r^2)⁻¹)
  have hd : 0 < r^2-u/4 := by linarith [hu.2]
  have hsub : 0 < 1-x := sub_pos.mpr hx1
  have hxden : r^2*(1-x) = r^2-u/4 := by dsimp [x]; field_simp [hr.ne']
  rw [← hxden]
  field_simp [hr.ne',hsub.ne']
  ring

/-- The power series in Appendix F.3, indexed by n+1 to start at the first positive power. -/
theorem conditional_squared_hasSum {u : ℝ} (hu : u ∈ Ico 0 1) :
    HasSum (fun n : ℕ ↦ u ^ (n + 1) / (2 * ((n : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 - 1)))
      (conditionalCurve (Real.sqrt u)) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have hpos (n : ℕ) : ∀ᵐ t ∂μ, 0 ≤ term u n t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    unfold term
    have hu' := hu.1
    positivity
  have hcoef (n : ℕ) : (∫ t, ‖term u n t‖ ∂μ) = coefficient u n := by
    rw [show (∫ t, ‖term u n t‖ ∂μ) = ∫ t, term u n t ∂μ from integral_congr_ae
      ((hpos n).mono fun t ht ↦ Real.norm_of_nonneg ht), (integral_term u n).2]
  have hsum : Summable (coefficient u) := by
    have hg := ((hasSum_geometric_of_lt_one hu.1 hu.2).summable).mul_right u
    apply hg.of_nonneg_of_le
    · intro n
      have h : 1 ≤ 2*((n:ℝ)+1)*(4*((n:ℝ)+1)^2-1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ), pow_nonneg (Nat.cast_nonneg (α :=
          ℝ) n) 3]
      exact div_nonneg (pow_nonneg hu.1 _) (by linarith)
    · intro n
      have h : 1 ≤ 2*((n:ℝ)+1)*(4*((n:ℝ)+1)^2-1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ), pow_nonneg (Nat.cast_nonneg (α :=
          ℝ) n) 3]
      simpa [coefficient,pow_succ] using div_le_self (pow_nonneg hu.1 (n+1)) h
  have h := hasSum_integral_of_summable_integral_norm (μ := μ) (fun n ↦ (integral_term u n).1)
    (show Summable (fun n ↦ ∫ t, ‖term u n t‖ ∂μ) by simpa only [hcoef] using hsum)
  have hI : (∫ t, ∑' n, term u n t ∂μ) = conditionalCurve (Real.sqrt u) := by
    rw [show (∫ t, ∑' n, term u n t ∂μ) = ∫ t, integrand u t ∂μ from
      setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ sum_term hu ht),
      gap_integral ⟨hu.1,hu.2.le⟩]
  rw [hI] at h
  simpa only [show ∀ n, (∫ t, term u n t ∂μ) = coefficient u n from fun n ↦ (integral_term u n).2,
    coefficient] using h

end Papers.arxiv_2611_30220.BinaryCrossover
