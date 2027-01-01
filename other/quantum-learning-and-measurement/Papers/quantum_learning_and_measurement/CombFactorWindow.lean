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

public import Papers.quantum_learning_and_measurement.CombFactorTrig
public import Papers.quantum_learning_and_measurement.CombFactorWitness

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Centered Cauchy windows as admissible tests

For a complex polynomial p, subtract its value at the interior point
(R−κ)/(R+κ). This cancels the lower pole of the Cauchy window. Integrating
the resulting admissible trial gives zero, including after squaring the
trial. The real part therefore has half its squared integral.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Polynomial MeasureTheory Real
open scoped Topology

variable {κ R : ℝ} {u : ℝ → ℂ}

/-- `window` is given by `(1 + (R⁻¹ * x)^2)⁻¹`. -/
def window (R x : ℝ) : ℝ := (1 + (R⁻¹ * x)^2)⁻¹

theorem window_nonneg (R x : ℝ) : 0 ≤ window R x := by
  unfold window
  positivity

theorem window_le (R x : ℝ) : window R x ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))

theorem window_integrable (hr : 0 < R) : Integrable (window R) :=
  integrable_inv_one_add_mul_sq (inv_ne_zero hr.ne')

theorem window_integral (hr : 0 < R) : (∫ x, window R x) = π * R := by
  unfold window
  rw [integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hr), div_inv_eq_mul]

theorem window_scale (hr : 0 < R) (y : ℝ) : window R (R * y) = (1 + y^2)⁻¹ := by
  rw [window, inv_mul_cancel_left₀ hr.ne']

theorem window_cancel (hr : 0 < R) (x : ℝ) :
    (window R x : ℂ) * (-(R : ℂ) + Complex.I * x) * (R + Complex.I * x) = -((R : ℂ)^2) := by
  rw [mul_assoc, show (-(R : ℂ) + Complex.I * x) * (R + Complex.I * x) =
      -(R : ℂ)^2 + Complex.I^2 * x^2 by ring, Complex.I_sq]
  have h : window R x * (-R^2 + -1 * x^2) = -(R^2) := by
    unfold window
    field_simp
    ring
  exact_mod_cast h

/-- `center` is given by `((R : ℂ) - κ) / (R + κ)`. -/
def center (κ R : ℝ) : ℂ := ((R : ℂ) - κ) / (R + κ)

theorem window_center (hk : 0 < κ) (hr : 0 < R) (x : ℝ) :
    (window R x : ℂ) * (cayley κ x - center κ R) =
      (cayley κ x - 1)^2 *
        (-((R : ℂ)^2) / (((R : ℂ) + κ) * (regulator κ R).eval (cayley κ x))) := by
  have hn : (R : ℂ) + κ ≠ 0 := by exact_mod_cast (add_pos hr hk).ne'
  have hc : (cayley κ x - center κ R) * ((R : ℂ) + κ) =
      (1 - cayley κ x) * (-(R : ℂ) + Complex.I * x) := by
    have h := regulator_at_cayley hk (-R) x
    rw [regulator_eval, Complex.ofReal_neg] at h
    rw [center, sub_mul, div_mul_cancel₀ _ hn, ← h]
    ring
  have hd := regulator_nonzero hk hr (cayley_norm hk x).le
  rw [← mul_div_assoc, eq_div_iff (mul_ne_zero hn hd), ← mul_assoc,
    mul_assoc (window R x : ℂ) (cayley κ x - _), hc, regulator_at_cayley hk]
  calc
    _ = (cayley κ x - 1)^2 * ((window R x : ℂ) * (-(R : ℂ) + Complex.I * x) *
        (R + Complex.I * x)) := by ring
    _ = _ := by rw [window_cancel hr]

/-- `centered` is given by `(window R x : ℂ) * (p.eval (cayley κ x) - p.eval (center κ R))`. -/
def centered (κ R : ℝ) (p : ℂ[X]) (x : ℝ) : ℂ :=
  (window R x : ℂ) * (p.eval (cayley κ x) - p.eval (center κ R))

theorem centered_re (κ R : ℝ) (p : ℂ[X]) (x : ℝ) :
    (centered κ R p x).re =
      window R x * ((p.eval (cayley κ x)).re - (p.eval (center κ R)).re) := by
  simp [centered]

theorem centered_admissible (hk : 0 < κ) (hr : 0 < R) (p : ℂ[X]) :
    FrequencyTrial (centered κ R p) := by
  let a := center κ R
  let q := p - C (p.eval a)
  let d := q /ₘ (X - C a)
  have hd : ∀ z : ℂ, p.eval z - p.eval a = (z - a) * d.eval z := by
    intro z
    have hh : q.IsRoot a := by change q.eval a = 0; simp [q]
    have he := congrArg (eval z) (mul_divByMonic_eq_iff_isRoot.mpr hh)
    rw [eval_mul, eval_sub, eval_X, eval_C] at he
    change _ = (z - a) * (q /ₘ (X - C a)).eval z
    rw [he]
    simp [q]
  have hn : (R : ℂ) + κ ≠ 0 := by exact_mod_cast (add_pos hr hk).ne'
  let A := C (-((R : ℂ)^2)) * d
  let B := C ((R : ℂ) + κ) * regulator κ R
  rw [frequencyTrial_iff hk]
  refine ⟨fun z => A.eval z / B.eval z, ⟨A, B, ?_, fun _ => rfl⟩, ?_⟩
  · intro z hz
    rw [show B = C ((R : ℂ) + κ) * regulator κ R from rfl, eval_mul, eval_C]
    exact mul_ne_zero hn (regulator_nonzero hk hr hz)
  · funext x
    dsimp only [centered, weighted, A, B]
    rw [hd, ← mul_assoc, window_center hk hr, eval_mul, eval_C, eval_mul, eval_C]
    ring

theorem FrequencyTrial.integrals (hu : FrequencyTrial u) :
    Integrable u ∧ (∫ x, u x) = 0 ∧
      Integrable (fun x => u x ^ 2) ∧ (∫ x, u x ^ 2) = 0 := by
  obtain ⟨f, hf, rfl⟩ := hu.to_disk (by norm_num : (0 : ℝ) < 1)
  have ha : AnalyticOnNhd ℂ f disk := fun _ hz => hf.analytic (mem_disk.mp hz)
  have hg : AnalyticOnNhd ℂ (fun z => (z - 1)^2 * f z^2) disk := by
    intro z hz
    have h : AnalyticAt ℂ (fun y : ℂ => y - 1) z := analyticAt_id.sub analyticAt_const
    exact (h.pow 2).mul ((ha z hz).pow 2)
  refine ⟨weighted_integrable zero_lt_one ha.continuousOn, integral_weighted zero_lt_one ha, ?_⟩
  have he : (fun x => (weighted 1 f x)^2) = weighted 1 (fun z => (z - 1)^2 * f z^2) := by
    funext x
    simp only [weighted]
    ring
  rw [he]
  exact ⟨weighted_integrable zero_lt_one hg.continuousOn, integral_weighted zero_lt_one hg⟩

theorem FrequencyTrial.square (hu : FrequencyTrial u) :
    Integrable (fun x => ‖u x‖^2) ∧ Integrable (fun x => (u x).re^2) ∧
    (∫ x, ‖u x‖^2) = 2 * ∫ x, (u x).re^2 := by
  obtain ⟨_, _, hs, h0⟩ := hu.integrals
  have hn : Integrable (fun x => ‖u x‖^2) := by
    simpa only [norm_pow] using hs.norm
  have hr : Integrable (fun x => (u x ^ 2).re) := hs.re
  have he : (fun x => (u x).re^2) =
      fun x => ((u x ^ 2).re + ‖u x‖^2) * (1 / 2 : ℝ) := by
    funext x
    rw [Complex.sq_norm, Complex.normSq_apply, sq (u x), Complex.mul_re]
    ring
  have hz : (∫ x, (u x ^ 2).re) = 0 :=
    (show (∫ x, (u x ^ 2).re) = (∫ x, u x ^ 2).re from integral_re hs).trans
      (by rw [h0, Complex.zero_re])
  rw [he, integral_mul_const, integral_add hr hn, hz]
  exact ⟨hn, (hr.add hn).mul_const _, by ring⟩

theorem FrequencyTrial.real_integral_zero (hu : FrequencyTrial u) :
    (∫ x, (u x).re) = 0 :=
  (show (∫ x, (u x).re) = (∫ x, u x).re from integral_re hu.integrals.1).trans
    (by rw [hu.integrals.2.1, Complex.zero_re])

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
