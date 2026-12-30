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

public import Papers.quantum_learning_and_measurement.LearnBridgeContrastBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The principal logarithms recover the unwrapped complex inner product
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

namespace Inverse

variable {a b c z y E O U V : ℂ}

theorem artanh_exact (hz : ‖z‖ ≤ 1 / 2) (hc : ‖c‖ ≤ 1 / 16)
    (he : (1 + z) / (1 - z) = Complex.exp (2 * c)) : artanh z = c := by
  have h₁ : ‖Complex.log (1+z) - Complex.log (1-z)‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (log_bound (disk_add hz))
      (log_bound (disk_sub hz))).trans_eq (by norm_num))
  have h₂ : ‖2*c‖ ≤ 2 := by rw [norm_mul,Complex.norm_ofNat]; linarith
  rw [artanh,← principal h₁,Complex.exp_sub,Complex.exp_log (disk_nonzero (disk_add hz)),
    Complex.exp_log (disk_nonzero (disk_sub hz)),he,principal h₂]
  ring

theorem Small.identify (h : Small a c) :
    artanh (odd a c / even a c) = c := by
  refine artanh_exact h.ratio h.radius ?_
  have ha : a ≠ 0 := norm_pos_iff.mp (by linarith [h.low])
  rw [← div_self h.even_ne,← add_div,← sub_div,div_div_div_cancel_right₀ h.even_ne]
  rw [even,odd,← mul_add,← mul_sub,Complex.cosh_add_sinh,Complex.cosh_sub_sinh,
    mul_div_mul_left _ _ ha,← Complex.exp_sub]
  congr 1
  ring

/-- `accepted` is given by `1/2 ≤ ‖E‖ ∧ ‖O/E‖ ≤ 1/2`. -/
def accepted (E O : ℂ) : Prop := 1/2 ≤ ‖E‖ ∧ ‖O/E‖ ≤ 1/2

open scoped Classical in
/-- `estimate` is given by `if accepted E O then artanh (O/E) else 0`. -/
def estimate (E O : ℂ) := if accepted E O then artanh (O/E) else 0

theorem Small.accepted (h : Small a c) : accepted (even a c) (odd a c) :=
  ⟨by linarith [h.even_low],h.ratio⟩

theorem Small.exact (h : Small a c) : estimate (even a c) (odd a c) = c := by
  rw [estimate,ite_eq_left h.accepted,h.identify]


end Inverse
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
