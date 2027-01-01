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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseUniform

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single arm pair repeated with one final sign measurement
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

variable {Z : Mat Wire} {c d : ℝ}


/-- Fields of `Arm` for A single arm pair repeated with one final sign measurement: `valid`,
`real`, `imaginary`. -/
structure Arm (v : ℝ) (Z : Mat Wire) (c d : ℝ) : Prop where
  /-- `Arm.valid` has type `cross channelSpace Z`. -/
  valid : cross channelSpace Z
  /-- `Arm.real` has type `(channel v * Z).trace = (c:ℂ)`. -/
  real : (channel v * Z).trace = (c:ℂ)
  /-- `Arm.imaginary` has type `(phaseDerivative v * Z).trace = Complex.I * d`. -/
  imaginary : (phaseDerivative v * Z).trace = Complex.I * d

/-- `basis` is given by `arms (√(1/2)) 0 0 1`. -/
def basis := arms (√(1/2)) 0 0 1

theorem basis_arm (v : ℝ) : Arm v basis v v := by
  have h : (√(1/2))^2 = (1/2:ℝ) := Real.sq_sqrt (by norm_num)
  refine ⟨arms_cross (by rw [h];norm_num) (by norm_num),?_,?_⟩
  · rw [basis,nominal_trace,h]
    norm_num
    ring
  · rw [basis,derivative_trace,h]
    norm_num
    ring

/-- `reward` is given by `((m:ℝ) * c^(m-1) * d)^2`. -/
def reward (m : ℕ) (c d : ℝ) := ((m:ℝ) * c^(m-1) * d)^2

theorem Arm.nominal (h : Arm v Z c d) (m : ℕ) :
    coherence (uniform m v) (fun _ => Z) = ((c^m:ℝ) : ℂ) := by
  rw [uniform_coherence,h.real,Complex.ofReal_pow]

theorem Arm.value (h : Arm v Z c d) (m : ℕ) :
    (slope (uniform m v) (uniform m 1) (fun _ => Z)).im = (m:ℝ) * c^(m-1) * d := by
  rw [uniform_slope,h.real,h.imaginary,← Complex.ofReal_pow,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul]
  rw [mul_comm Complex.I,← mul_assoc,← Complex.ofReal_mul,Complex.mul_I_im,Complex.ofReal_re]

theorem Arm.lower (h : Arm v Z c d) (hv : Visible v) (m : ℕ) :
    reward m c d ≤ J m v := by
  have he : ((channel v * Z).trace ^ m).im = 0 := by
    rw [← uniform_coherence,h.nominal,Complex.ofReal_im]
  obtain ⟨H,K,hj,hi⟩ := hv.joint_bit m h.valid he
  have hs : Stream.joint (phaseSpaces (Fin m)) H K := hj
  obtain ⟨hp,ht⟩ := hs.bit_test
  rw [← uniform_slope,h.value] at hi
  exact hi.symm.trans_le (hv.allowed hp ht)

theorem Arm.sign (h : Arm v Z c d) (m : ℕ) :
    ∃ E : Bool → Mat Q, (∀ b, (E b).PosSemidef) ∧ ∑ b, E b = 1 ∧
      (∀ b, rp (E b) (state (coherence (uniform m v) (fun _ => Z))) = 1/2) ∧
      protectedInfo (uniform m v) (uniform m 1) (fun _ => Z) E = reward m c d := by
  obtain ⟨E,he,h₁,h₂,h₃⟩ :=
    imaginary_measurement (coherence (uniform m v) (fun _ => Z))
      (by rw [h.nominal,Complex.ofReal_im]) (slope (uniform m v) (uniform m 1) (fun _ => Z))
  rw [h.value] at h₃
  exact ⟨E,he,h₁,h₂,h₃⟩

end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
