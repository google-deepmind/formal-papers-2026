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

public import Papers.quantum_learning_and_measurement.LearnBridgeLaw
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two-sided scalar Bernstein bound for products of block laws
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
  {x V s b : ℝ} {f : Y → ℝ} {n : ℕ}

theorem markov_pair
    (h₁ : Integrable (fun y => Real.exp (s * f y)) μ)
    (h₂ : Integrable (fun y => Real.exp (-s * f y)) μ) (hs : 0 ≤ s)
    (hp : ∫ y, Real.exp (s * f y) ∂μ ≤ Real.exp V)
    (hm : ∫ y, Real.exp (-s * f y) ∂μ ≤ Real.exp V) (b : ℝ) :
    μ.real {y | b < |f y|} ≤ 2 * Real.exp (V - s * b) := by
  let g := fun y => Real.exp (s * f y) + Real.exp (-s * f y)
  have hh : Integrable g μ := h₁.add h₂
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun y => show 0 ≤ g y by unfold g; positivity) hh (Real.exp (s*b))
  have sub : {y | b < |f y|} ⊆ {y | Real.exp (s*b) ≤ g y} := by
    intro y hy
    change b < |f y| at hy
    change Real.exp (s*b) ≤ g y
    have hle := mul_le_mul_of_nonneg_left hy.le hs
    rcases le_total 0 (f y) with h0 | h0
    · rw [abs_of_nonneg h0] at hle
      exact (Real.exp_le_exp.mpr hle).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · rw [abs_of_nonpos h0, mul_neg, ← neg_mul] at hle
      exact (Real.exp_le_exp.mpr hle).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _), mul_comm, two_mul]
  unfold g at h
  rw [integral_add h₁ h₂] at h
  exact (mul_le_mul_of_nonneg_left (measureReal_mono sub) (Real.exp_pos _).le).trans
    (h.trans (add_le_add hp hm))

theorem balanced_tilt (hx : 0 < x) (hV : 0 ≤ V) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1/4 ∧
    16*s^2*V - s*(8*(Real.sqrt (x*V)+x)) ≤ -x := by
  let a := Real.sqrt x
  let b := Real.sqrt V
  have ha : 0 < a := Real.sqrt_pos.mpr hx
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha' : a^2 = x := Real.sq_sqrt hx.le
  have hb' : b^2 = V := Real.sq_sqrt hV
  let s := a / (4*(b+a))
  have hs : 0 ≤ s := by unfold s; positivity
  have he : s * (4*(b+a)) = a := div_mul_cancel₀ _ (by positivity)
  have hm : 4*s*b ≤ a := by nlinarith
  have hk : 16*s^2*V ≤ x := by
    rw [← hb', ← ha']
    nlinarith [sq_le_sq₀ (show 0 ≤ 4*s*b by positivity) ha.le |>.mpr hm]
  have hh : s * (8*(Real.sqrt (x*V)+x)) = 2*x := by
    rw [Real.sqrt_mul hx.le]
    change s*(8*(a*b+x)) = 2*x
    nlinarith [congrArg (fun y => y*a) he]
  refine ⟨s, hs, ?_, by linarith⟩
  rw [show s = a / (4*(b+a)) from rfl, div_le_iff₀ (by positivity)]
  linarith

theorem repeated_exp
    (h₁ : Integrable (fun y => Real.exp (s * f y)) μ)
    (hp : ∫ y, Real.exp (s * f y) ∂μ ≤ Real.exp (16 * s ^ 2 * V)) (n : ℕ) :
    Integrable (fun w : Fin n → Y => Real.exp (s * ∑ j, f (w j))) (Measure.pi (fun _ => μ)) ∧
    (∫ w : Fin n → Y, Real.exp (s * ∑ j, f (w j)) ∂Measure.pi (fun _ => μ)) ≤
      Real.exp (16*s^2*(n*V)) := by
  simp_rw [Finset.mul_sum, Real.exp_sum]
  refine ⟨Integrable.fintype_prod (ι := Fin n) (E := Y) (𝕜 := ℝ)
    (μ := fun _ => μ) (f := fun _ y => Real.exp (s * f y)) (fun _ => h₁), ?_⟩
  rw [integral_fintype_prod_eq_pow (fun y => Real.exp (s * f y)), Fintype.card_fin,
    mul_left_comm (16*s^2) (n:ℝ) V, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) hp n

theorem bernstein_iid (hx : 0 < x) (hV : 0 ≤ V)
    (h : ∀ s : ℝ, |s| ≤ 1/4 → Integrable (fun y => Real.exp (s * f y)) μ ∧
      ∫ y, Real.exp (s * f y) ∂μ ≤ Real.exp (16*s^2*V)) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => μ)).real {w | 8 * (Real.sqrt (x * (n*V)) + x) <
      |∑ j, f (w j)|} ≤ 2 * Real.exp (-x) := by
  obtain ⟨s, hs, hs', hbal⟩ := balanced_tilt hx (show 0 ≤ n*V by positivity)
  have h₁ := h s (by rwa [abs_of_nonneg hs])
  have h₂ := h (-s) (by rwa [abs_neg, abs_of_nonneg hs])
  obtain ⟨hi, hp⟩ := repeated_exp h₁.1 h₁.2 n
  obtain ⟨hj, hm⟩ := repeated_exp h₂.1 h₂.2 n
  rw [neg_sq] at hm
  refine (markov_pair (f := fun w : Fin n → Y => ∑ j, f (w j)) hi hj hs hp hm _).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbal) (by norm_num)


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
