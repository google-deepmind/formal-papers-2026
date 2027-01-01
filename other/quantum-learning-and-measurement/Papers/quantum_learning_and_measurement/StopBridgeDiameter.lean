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

public import Papers.quantum_learning_and_measurement.StopBridgeCayley

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

open Complex (I)

/-- `rational` is given by `2*a/(1+a^2)`. -/
def rational (a : ℝ) := 2*a/(1+a^2)
/-- `diameter` is given by `2*arctan (16*t/(64+t^2))`. -/
def diameter (t : ℝ) := 2*arctan (16*t/(64+t^2))

theorem rational_factor (a : ℝ) :
    (1+(a:ℂ)^2) * (rational a : ℂ) = 2*a := by
  exact_mod_cast (mul_div_cancel₀ (2*a) (by positivity : (1+a^2:ℝ) ≠ 0))

theorem real_divisor (a : ℝ) :
    divisor (a:ℂ) = (1+(a:ℂ)^2) * (1 - I*(rational a:ℂ)) := by
  unfold divisor
  linear_combination I * rational_factor a

theorem real_ne (a : ℝ) : (1+(a:ℂ)^2) ≠ 0 := by
  exact_mod_cast (by positivity : (1+a^2:ℝ) ≠ 0)

theorem real_inverse (a : ℝ) :
    inverse (a:ℂ) = circle (2*arctan (rational a)) := by
  rw [inverse,real_divisor,cayley,
    show (1+(a:ℂ)^2+2*I*a) = (1+(a:ℂ)^2) * (1 + I*(rational a:ℂ)) by
      linear_combination -I * rational_factor a,
    mul_div_mul_left _ _ (real_ne a)]

theorem real_branch (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    0 < (candidate (a:ℂ)).re ∨ candidate (a:ℂ) = 0 := by
  have hh : candidate (a:ℂ) =
      ((2*(1-a^2)/(1+a^2):ℝ):ℂ) / (1 + I*((-rational a:ℝ):ℂ)) := by
    rw [candidate,real_divisor,Complex.ofReal_neg,mul_neg,← sub_eq_add_neg,← div_div]
    push_cast
    ring
  rw [hh]
  exact branch _ _ (div_nonneg (by nlinarith [ha.1,ha.2]) (by positivity))

theorem diameter_formula (t : ℝ) : diameter t = 2 * arctan (rational (t/8)) := by
  rw [diameter,rational]
  congr 2
  field_simp
  ring

theorem diameter_map (ht : t ∈ Set.Icc (-8 : ℝ) 8) :
    halfMap (circle (diameter t)) = t := by
  have ha : t/8 ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hn : divisor ((t/8:ℝ):ℂ) ≠ 0 := by
    rw [real_divisor]
    exact mul_ne_zero (real_ne _) (one_sub_i _)
  rw [diameter_formula,← real_inverse,half_inverse hn (real_branch ha)]
  push_cast
  ring

end Local
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
