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

public import Papers.quantum_learning_and_measurement.LearnBridgeFourLevels

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact measurement of the real and imaginary parts on fresh trials
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open InnerProductSpace

namespace Readout

variable {G : ℝ} {P Q : Spectrum ι M}
  {α : Type} [Fintype α] [DecidableEq α]
open QuantumLearning.Stationary.Wick.Path

namespace Budget
variable (A : Budget ι G) (u v : Path ι) (P : Spectrum ι M) (p : Phase) (odd : Bool)

theorem four_reduced :
    ((A.four u v p odd).probability P : ℂ) =
      (u.contrast u P A.strength odd + v.contrast v P A.strength odd +
        p.z * u.contrast v P A.strength odd + conj (p.z * u.contrast v P A.strength odd)) / 4 := by
  rw [A.four_formula]
  simp only [Fintype.sum_bool,Phase.select,choose,Bool.false_eq_true,↓reduceIte,
    map_one,map_mul,one_mul,mul_one,p.conj_unit]
  rw [u.contrast_swap v]
  ring

theorem four_sum :
    (A.four u v p odd).probability P + (A.four u v p.opposite odd).probability P =
      ((u.contrast u P A.strength odd).re + (v.contrast v P A.strength odd).re) / 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,A.four_reduced,A.four_reduced,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_ofNat]
  have h (w : Path ι) : ((w.contrast w P A.strength odd).re : ℂ) =
      w.contrast w P A.strength odd := by
    cases odd
    · rw [w.even_diag,Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.ofReal_sub,
        Complex.ofReal_one]
    rw [w.odd_diag,Complex.ofReal_re]
  simp only [h,Phase.opposite,neg_mul,map_neg]
  ring

theorem odd_sum :
    (A.four u v p true).probability P + (A.four u v p.opposite true).probability P =
      (u.oddMass P A.strength + v.oddMass P A.strength) / 2 := by
  rw [A.four_sum,u.odd_diag,v.odd_diag,Complex.ofReal_re,Complex.ofReal_re]

/-- `difference` is given by `(A.four u v p odd).probability P - (A.four u v p.opposite
odd).probability P`. -/
def difference :=
  (A.four u v p odd).probability P - (A.four u v p.opposite odd).probability P

theorem difference_eq :
    A.difference u v P p odd = (p.z * u.contrast v P A.strength odd).re := by
  apply Complex.ofReal_injective
  rw [difference,Complex.ofReal_sub,A.four_reduced,A.four_reduced,Complex.re_eq_add_conj]
  simp only [Phase.opposite,neg_mul,map_neg]
  ring

theorem real_part :
    A.difference u v P Phase.direct odd = (u.contrast v P A.strength odd).re := by
  rw [A.difference_eq]
  simp [Phase.direct]

theorem imag_part :
    A.difference u v P Phase.quadrature odd = (u.contrast v P A.strength odd).im := by
  rw [A.difference_eq]
  simp [Phase.quadrature,Complex.mul_re]

theorem reconstruct :
    (A.difference u v P Phase.direct odd : ℂ) +
      (A.difference u v P Phase.quadrature odd : ℂ) * Complex.I =
      u.contrast v P A.strength odd := by
  rw [A.real_part,A.imag_part,Complex.re_add_im]


end Budget
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
