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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseRotation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two possible rotations of the second branch have opposite phases
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Encoder
variable {b c s : ℝ}


/-- `wave` is given by `Complex.exp ((x:ℂ)*Complex.I)`. -/
def wave (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)
/-- `plus` is given by `passed v (amplitude v)`. -/
def plus (v : ℝ) := passed v (amplitude v)
/-- `minus` is given by `passed v (-amplitude v)`. -/
def minus (v : ℝ) := passed v (-amplitude v)
/-- `correction` is given by `transform (strength m v) (kept m v) (runSin m v)`. -/
def correction (m : ℕ) (v : ℝ) :=
  transform (strength m v) (kept m v) (runSin m v)

theorem wave_eq (x : ℝ) : wave x = phasor (Real.cos x) (Real.sin x) := by
  rw [wave,phasor,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin,mul_comm]

theorem wave_conj (x : ℝ) : conj (wave x) = wave (-x) := by
  rw [wave_eq,wave_eq,phasor,phasor]
  rw [Real.cos_neg,Real.sin_neg,map_add,map_mul,Complex.conj_I,
    Complex.conj_ofReal,Complex.conj_ofReal,Complex.ofReal_neg,mul_neg,neg_mul]

theorem wave_two (x : ℝ) : wave x * wave x = wave (2*x) := by
  simp only [wave,← Complex.exp_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 1
  ring

theorem wave_neg (hv : Valid v) :
    wave (-Real.arccos v) = phasor v (-amplitude v) := by
  rw [wave_eq,Real.cos_neg,Real.sin_neg,Real.sin_arccos,
    Real.cos_arccos (by linarith only [hv.1]) hv.2.le]
  rfl

theorem correction_unitary (hv : Valid v) (hm : 0 < m) :
    (correction m v)ᴴ * correction m v = 1 := by
  apply fixed (range hv hm) (on_circle (valid_sq hv)) (run hv m)
  rw [phase_sine hv hm,← cos_gamma hv hm,Real.cos_sq_add_sin_sq]

theorem identify (hv : Valid v) (hm : 0 < m) :
    correction m v *ᵥ plus v (right (strength m v)) =
      wave (gamma m v) • plus v (left (strength m v)) ∧
    correction m v *ᵥ minus v (right (strength m v)) =
      wave (-gamma m v) • minus v (left (strength m v)) := by
  have h := on_circle (valid_sq hv)
  have ht : v^2 + (-amplitude v)^2 = 1 := by rw [neg_sq,h]
  rw [plus,minus,correction,matching (range hv hm) h (run hv m),
    matching (range hv hm) ht (run hv m),wave_eq,wave_eq,Real.cos_neg,
    Real.sin_neg,cos_gamma hv hm,mul_neg,phase_sine hv hm]
  exact ⟨rfl,rfl⟩

end Encoder
end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
