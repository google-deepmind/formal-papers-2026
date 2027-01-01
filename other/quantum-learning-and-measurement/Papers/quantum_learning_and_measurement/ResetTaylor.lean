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

public import Papers.quantum_learning_and_measurement.PhasePower

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A cubic loss for two tested powers in the closed disk
-/

noncomputable section
namespace QuantumLearning.Reset

/-- `even` is given by `((c+h)^n + (c-h)^n)/2`. -/
def even (c h : ℂ) (n : ℕ) : ℂ := ((c+h)^n + (c-h)^n)/2

/-- `odd` is given by `((c+h)^n - (c-h)^n)/2`. -/
def odd (c h : ℂ) (n : ℕ) : ℂ := ((c+h)^n - (c-h)^n)/2

/-- `slope` is given by `(n:ℂ)*c^(n-1)*h`. -/
def slope (c h : ℂ) (n : ℕ) : ℂ := (n:ℂ)*c^(n-1)*h

variable {c h : ℂ}

lemma even_step (c h : ℂ) (n : ℕ) :
    even c h (n+1) = c*even c h n + h*odd c h n := by
  simp only [even,odd,pow_succ]
  ring

lemma odd_step (c h : ℂ) (n : ℕ) :
    odd c h (n+1) = c*odd c h n + h*even c h n := by
  simp only [even,odd,pow_succ]
  ring

lemma slope_step (c h : ℂ) (n : ℕ) :
    slope c h (n+1) = c*slope c h n + h*c^n := by
  cases n with
  | zero => simp [slope]
  | succ n =>
    simp only [slope,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    ring

lemma even_disk (hp : ‖c + h‖ ≤ 1) (hm : ‖c - h‖ ≤ 1) (n : ℕ) :
    ‖even c h n‖ ≤ 1 := by
  have h1 := pow_le_one₀ (norm_nonneg (c+h)) hp (n := n)
  have h2 := pow_le_one₀ (norm_nonneg (c-h)) hm (n := n)
  unfold even
  rw [norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow,norm_pow]
  linarith

theorem odd_remainder (hp : ‖c + h‖ ≤ 1) (hm : ‖c - h‖ ≤ 1) (n : ℕ) :
    ‖odd c h n‖ ≤ n*‖h‖ ∧
    ‖even c h n - c^n‖ ≤ n*((n:ℝ)-1)/2*‖h‖^2 ∧
    ‖odd c h n - slope c h n‖ ≤ n*((n:ℝ)-1)*(n-2:ℝ)/6*‖h‖^3 := by
  have hc : ‖c‖ ≤ 1 := by
    have he := even_disk hp hm 1
    rwa [show even c h 1 = c by unfold even; ring] at he
  induction n with
  | zero => simp [even,odd,slope]
  | succ n ih =>
    obtain ⟨ho,he,hr⟩ := ih
    have cm : ∀ x : ℂ, ‖c*x‖ ≤ ‖x‖ := fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hc
    have hn := norm_nonneg h
    have h1 := even_disk hp hm n
    rw [Nat.cast_succ]
    refine ⟨?_,?_,?_⟩
    · rw [odd_step]
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add ((cm _).trans ho)
        (show ‖h*even c h n‖ ≤ ‖h‖ by
          rw [norm_mul]; exact mul_le_of_le_one_right hn h1)).trans ?_
      exact le_of_eq (by ring)
    · rw [even_step,pow_succ]
      rw [show c*even c h n + h*odd c h n - c^n*c =
        c*(even c h n-c^n)+h*odd c h n by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul h]
      refine (add_le_add ((cm _).trans he) (mul_le_mul_of_nonneg_left ho hn)).trans ?_
      exact le_of_eq (by ring)
    · rw [odd_step,slope_step]
      rw [show c*odd c h n + h*even c h n - (c*slope c h n+h*c^n) =
        c*(odd c h n-slope c h n)+h*(even c h n-c^n) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul h]
      refine (add_le_add ((cm _).trans hr) (mul_le_mul_of_nonneg_left he hn)).trans ?_
      exact le_of_eq (by ring)

theorem midpoint_power_lower (hp : ‖c + h‖ ≤ 1) (hm : ‖c - h‖ ≤ 1) (n : ℕ) :
    (n:ℝ)*‖h‖*(‖c‖^(n-1) - ((n:ℝ)*‖h‖)^2/6) ≤
        ‖(c+h)^n-(c-h)^n‖/2 := by
  have hr := (odd_remainder hp hm n).2.2
  have ht := norm_sub_norm_le (slope c h n) (odd c h n)
  rw [norm_sub_rev] at ht
  have hq : (n:ℝ)*((n:ℝ)-1)*(n-2:ℝ) ≤ (n:ℝ)^3 := by
    cases n with
    | zero => norm_num
    | succ n =>
      rw [Nat.cast_succ]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h3 := mul_le_mul_of_nonneg_right hq (show (0:ℝ) ≤ ‖h‖^3 by positivity)
  have hs : ‖slope c h n‖ = n*‖c‖^(n-1)*‖h‖ := by
    simp [slope,norm_pow]
  rw [hs] at ht
  rw [show ‖(c+h)^n-(c-h)^n‖/2 = ‖odd c h n‖ by
    rw [odd,norm_div,Complex.norm_ofNat]]
  linarith

end QuantumLearning.Reset


end

end Papers.quantum_learning_and_measurement
