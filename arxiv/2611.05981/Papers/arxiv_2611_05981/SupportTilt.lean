module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.SupportIntensity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A change-of-mean bound for every Poissonized event
-/

namespace Papers.arxiv_2611_05981.PoissonSupport

public section

noncomputable section

open Real Finset MeasureTheory ProbabilityTheory SoftField
open scoped NNReal ENNReal

open Neighborhood

variable {a b : ℝ≥0} {D : ℝ}

/-- Poisson singleton mass as a real number. -/
@[expose] def atom (a : ℝ≥0) (j : ℕ) := (poissonMeasure a).real {j}

theorem atom_prob (a : ℝ≥0) : Prob (atom a) := by
  refine ⟨fun j ↦ measureReal_nonneg, ?_⟩
  change HasSum (fun j ↦ (poissonMeasure a).real {j}) 1
  simp only [poissonMeasure_real_singleton]
  exact hasSum_one_poissonMeasure a

variable {K : ℝ}

private theorem exponent (ha : 1 ≤ (b : ℝ)) (he : ((a : ℝ) - b) ^ 2 ≤ K * b) :
    -a + -(a : ℝ) ≤ K + -(b : ℝ) + -((a : ℝ) ^ 2 / b) := by
  have hb : 0 < (b : ℝ) := lt_of_lt_of_le zero_lt_one ha
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, le_sub_comm, div_le_iff₀ hb]
  nlinarith only [he]

theorem atom_square (hb : 1 ≤ (b : ℝ)) (he : ((a : ℝ) - b) ^ 2 ≤ K * b) (j : ℕ) :
    atom a j ^ 2 ≤ exp K * atom b j * atom (a ^ 2 / b) j := by
  have h : 0 < (b : ℝ) := lt_of_lt_of_le zero_lt_one hb
  have hp : (a : ℝ) ^ j * (a : ℝ) ^ j =
      (b : ℝ) ^ j * ((a : ℝ) ^ 2 / b) ^ j := by
    rw [← mul_pow, ← mul_pow, mul_div_cancel₀ _ h.ne', sq]
  have ht := exp_monotone (exponent hb he)
  rw [exp_add, exp_add, exp_add] at ht
  simp only [atom, poissonMeasure_real_singleton, NNReal.coe_div, NNReal.coe_pow]
  calc
    _ = (exp (-(a : ℝ)) * exp (-(a : ℝ))) *
        ((a : ℝ) ^ j * (a : ℝ) ^ j) / j.factorial ^ 2 := by ring
    _ ≤ (exp K * exp (-(b : ℝ)) * exp (-((a : ℝ) ^ 2 / b))) *
        ((b : ℝ) ^ j * ((a : ℝ) ^ 2 / b) ^ j) / j.factorial ^ 2 := by
      rw [hp]
      gcongr
    _ = _ := by ring

private theorem two_le {x y z : ℝ} (hz : 0 ≤ y + z) (hx : x ^ 2 ≤ y * z) :
    2 * x ≤ y + z := by
  by_contra! h
  nlinarith only [sq_nonneg (y - z), hx, mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg
    (hz.trans_lt h) hz)]

theorem atom_tilt (hb : 1 ≤ (b : ℝ)) (he : ((a : ℝ) - b) ^ 2 ≤ K * b) (j : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (D : ℝ) :
    2 * (atom a j * x) ≤ exp (2 * D) * (atom b j * x) +
      exp (K - 2 * D) * atom (a ^ 2 / b) j := by
  have h₁ := (atom_prob b).pos j
  have h₂ := (atom_prob (a ^ 2 / b)).pos j
  have h₀ := hx.1
  refine two_le (by positivity) ?_
  rw [mul_pow]
  have h := mul_le_mul (atom_square hb he j) (pow_le_of_le_one h₀ hx.2 (by decide : 2 ≠ 0))
    (sq_nonneg x) (by positivity)
  exact h.trans_eq (by
    rw [show exp K = exp (2 * D) * exp (K - 2 * D) by rw [← exp_add]; ring_nf]
    ring)

theorem tilt_of_square (hb : 1 ≤ (b : ℝ)) (he : ((a : ℝ) - b) ^ 2 ≤ K * b)
    (hK : K ≤ D) (hD : 1 ≤ D)
    {f : ℕ → ℝ} (hf : Pay f) (ht : avg (atom b) f ≤ exp (-(4 * D))) :
    avg (atom a) f ≤ exp (-D) := by
  have hu := ((atom_prob b).summable hf).hasSum.mul_left (exp (2 * D))
  have hv := (atom_prob (a ^ 2 / b)).total.mul_left (exp (K - 2 * D))
  have hs := ((atom_prob a).summable hf).hasSum.mul_left 2
  have h : 2 * avg (atom a) f ≤ exp (2 * D) * avg (atom b) f + exp (K - 2 * D) * 1 :=
    hasSum_le (fun j ↦ atom_tilt hb he j (hf j) D) hs (hu.add hv)
  have hh : exp (2 * D) * avg (atom b) f ≤ exp (-D) :=
    (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans
      (by rw [← exp_add]; exact exp_monotone (by linarith only [hD]))
  have hh' : exp (K - 2 * D) ≤ exp (-D) := exp_monotone (by linarith only [hK])
  linarith only [h, hh, hh']

theorem tilt (hb : 1 ≤ (b : ℝ)) (he : |(a : ℝ) - b| ≤ 1) (hD : 1 ≤ D)
    {f : ℕ → ℝ} (hf : Pay f) (ht : avg (atom b) f ≤ exp (-(4 * D))) :
    avg (atom a) f ≤ exp (-D) := by
  refine tilt_of_square hb ?_ hD hD hf ht
  have h : ((a : ℝ) - b) ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
  simpa only [one_mul] using h.trans hb

end

end

end Papers.arxiv_2611_05981.PoissonSupport
