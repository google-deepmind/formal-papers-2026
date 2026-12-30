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

public import Papers.quantum_learning_and_measurement.LearnBridgeReadoutProbability

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The phase is unchanged by reversing the entire modulation
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

open QuantumLearning.Stationary.Dual

namespace Path

variable (u v : Path ι) (P : Spectrum ι M) (g : ι → ℝ)

/-- `rev` in the phase is unchanged by reversing the entire modulation. -/
def rev : Path ι where
  atLabel i t := -u.atLabel i t
  strong i := (u.strong i).neg
  small i t := by rw [abs_neg]; exact u.small i t

/-- `flip` is given by `if b then u.rev else u`. -/
def flip (b : Bool) := if b then u.rev else u

/-- `polarity` is given by `if b then -1 else 1`. -/
def polarity (b : Bool) : ℂ := if b then -1 else 1

/-- `parity` is given by `if odd then polarity b else 1`. -/
def parity (odd b : Bool) := if odd then polarity b else 1

theorem polarity_conj (b : Bool) : conj (polarity b) = polarity b := by
  cases b <;> simp [polarity]

theorem parity_conj (odd b : Bool) : conj (parity odd b) = parity odd b := by
  cases odd <;> simp [parity,polarity_conj]

theorem parity_norm (odd b : Bool) : ‖parity odd b‖ = 1 := by
  cases odd <;> cases b <;> simp [parity,polarity]

theorem signal_rev (t : ℝ) : u.rev.signal P g t = -u.signal P g t := by
  simp [signal,rev]

theorem shift_rev : u.rev.shift P g = -u.shift P g := by
  simp only [shift,signal_rev,integral_neg]

theorem phase_rev : u.rev.phase P g = u.phase P g := by
  simp only [phase,corner,overlap,signal_rev,inner_neg_left,inner_neg_right,neg_neg]

theorem shift_flip (b : Bool) : (u.flip b).shift P g = polarity b • u.shift P g := by
  cases b <;> simp [flip,polarity,shift_rev]

theorem phase_flip (b : Bool) : (u.flip b).phase P g = u.phase P g := by
  cases b <;> simp [flip,phase_rev]

/-- `dot` is given by `inner ℂ (u.shift P g) (v.shift P g)`. -/
def dot := inner ℂ (u.shift P g) (v.shift P g)
/-- `common` is given by `Complex.exp (-conj (u.phase P g) - v.phase P g)`. -/
def common := Complex.exp (-conj (u.phase P g) - v.phase P g)
/-- `visibility` is given by `u.common v P g * Complex.exp (u.dot v P g)`. -/
def visibility := u.common v P g * Complex.exp (u.dot v P g)

theorem common_norm : ‖u.common v P g‖ =
    Real.exp (-(‖u.shift P g‖^2 + ‖v.shift P g‖^2)/2) := by
  rw [common,Complex.norm_exp,Complex.sub_re,Complex.neg_re,Complex.conj_re,
    u.phase_re,v.phase_re]
  congr 1
  ring

theorem common_flip (a b : Bool) :
    (u.flip a).common (v.flip b) P g = u.common v P g := by
  rw [common,phase_flip,phase_flip]
  rfl

theorem dot_flip (a b : Bool) :
    (u.flip a).dot (v.flip b) P g = polarity a * polarity b * u.dot v P g := by
  rw [dot,shift_flip,shift_flip,inner_smul_left,inner_smul_right,polarity_conj,mul_assoc]
  rfl

theorem visible_swap : v.visibility u P g = conj (u.visibility v P g) := by
  simp only [visibility,dot,common,map_mul,← Complex.exp_conj,map_sub,map_neg,
    starRingEnd_self_apply,inner_conj_symm]
  rw [show -conj (v.phase P g) - u.phase P g = -u.phase P g - conj (v.phase P g) by ring]

theorem visibility_flip (a b : Bool) :
    (u.flip a).visibility (v.flip b) P g =
      u.common v P g * Complex.exp (polarity a * polarity b * u.dot v P g) := by
  rw [visibility,u.common_flip,u.dot_flip]


end Path
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
