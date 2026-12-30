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

public import Papers.quantum_learning_and_measurement.LearnBridgeParityOverlap

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A binary signed control and its rare odd outcome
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

theorem Setup.probability_formula (D : Setup ι α G) (P : Spectrum ι M) :
    (D.probability P : ℂ) = ∑ a, ∑ b, conj (D.weight a) * D.weight b *
      (D.profile a).visibility (D.profile b) P D.strength := by
  rw [D.probability_eq,D.response]
  simp only [Setup.vis,visibility,common,dot,Complex.exp_add]

/-- Fields of `Budget` for A binary signed control and its rare odd outcome: `strength`, `nonneg`,
`total`. -/
structure Budget (ι : Type) [Fintype ι] (G : ℝ) where
  /-- `Budget.strength` has type `ι → ℝ`. -/
  strength : ι → ℝ
  /-- `Budget.nonneg` has type `∀ i, 0 ≤ strength i`. -/
  nonneg : ∀ i, 0 ≤ strength i
  /-- `Budget.total` has type `∑ i, strength i ≤ G`. -/
  total : ∑ i, strength i ≤ G

namespace Budget
variable (A : Budget ι G) (u v : Path ι) (P : Spectrum ι M)

/-- `halfAmplitude` is given by `(Real.sqrt 2 : ℂ) / 2`. -/
def halfAmplitude : ℂ := (Real.sqrt 2 : ℂ) / 2

theorem half_sq : halfAmplitude^2 = 1/2 := by
  rw [halfAmplitude,div_pow,← Complex.ofReal_pow,Real.sq_sqrt zero_le_two]
  norm_num

theorem half_conj : conj halfAmplitude = halfAmplitude := by simp [halfAmplitude,map_ofNat]

theorem half_norm : ‖halfAmplitude‖^2 = 1/2 := by
  rw [← norm_pow,half_sq]
  norm_num

/-- `pilot` in A binary signed control and its rare odd outcome. -/
def pilot : Setup ι Bool G where
  profile := u.flip
  strength := A.strength
  nonneg := A.nonneg
  total := A.total
  prepare _ := halfAmplitude
  detect j := parity true j * halfAmplitude
  prepared := by rw [Fintype.sum_bool,half_norm]; norm_num
  detected := by simp only [Fintype.sum_bool,norm_mul,parity_norm,one_mul,half_norm]; norm_num

theorem pilot_weight (j : Bool) : (A.pilot u).weight j = parity true j / 2 := by
  change halfAmplitude * conj (parity true j * halfAmplitude) = _
  rw [map_mul,parity_conj,half_conj,mul_left_comm,← sq,half_sq]
  ring

theorem pilot_law : (A.pilot u).probability P = u.oddMass P A.strength := by
  apply Complex.ofReal_injective
  rw [Setup.probability_formula,← u.odd_diag,contrast]
  simp only [A.pilot_weight,map_div₀,parity_conj,map_ofNat,sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change parity true i / 2 * (parity true j / 2) *
    (u.flip i).visibility (u.flip j) P A.strength = _
  ring

theorem pilot_diff (Q : Spectrum ι M) :
    |u.oddMass P A.strength - u.oddMass Q A.strength| ≤ metric G P Q := by
  rw [← A.pilot_law,← A.pilot_law]
  exact Setup.probability_diff _ _ _


end Budget
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
