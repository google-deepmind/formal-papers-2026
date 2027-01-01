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

public import Papers.quantum_learning_and_measurement.GateTetraBell

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The output of the two calls on the four inputs
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- `dI` is given by `if i.1 = i.2 then 1 else 0`. -/
def dI (i : Port) : ℤ := if i.1 = i.2 then 1 else 0
/-- `u` is given by `raw g i.1 i.2`. -/
def u (i : Port) (g : Label) : ℤ := raw g i.1 i.2
/-- `centered` is given by `u i g - 425*dI i`. -/
def centered (i : Port) (g : Label) : ℤ := u i g - 425*dI i
/-- `col` is given by `Matrix.of fun i g => (f:ℂ) * ((r:ℂ) * (dI i:ℂ) + (s:ℂ) * (centered i g:ℂ) /
489)`. -/
def col (r s : ℝ) : Matrix Port Label ℂ := Matrix.of fun i g =>
  (f:ℂ) * ((r:ℂ) * (dI i:ℂ) + (s:ℂ) * (centered i g:ℂ) / 489)

lemma raw_output : ∀ g : Label, ∀ i j : D,
    (∑ q : D, raw g i q * ∑ k : Port, turnInt (q,j) k * u k g) =
      3 * (122129 * dI (i,j) + 850 * centered (i,j) g) := by decide +kernel

theorem output : chain wire * S = col b (2*a) := by
  ext ⟨i,j⟩ g
  change ((chain wire) *ᵥ product (gate g) (gate g)) (i,j) = _
  rw [chain_product,wire_eq,smul_mulVec]
  have h (q : D) : (step *ᵥ choiKet (gate g)) (q,j) =
      ((∑ k : Port, turnInt (q,j) k * u k g : ℤ):ℂ)/(3*489) := by
    simp only [step,mulVec,dotProduct,choiKet,gate,of_apply,u,div_mul_div_comm,
      Int.cast_sum,Int.cast_mul,Finset.sum_div]
  simp_rw [Pi.smul_apply,smul_eq_mul,h]
  have hc := congrArg (fun z : ℤ => (z:ℂ)) (raw_output g i j)
  push_cast at hc
  simp only [gate,of_apply,col,Complex.ofReal_mul,
    mul_left_comm _ (f:ℂ),← Finset.mul_sum,mul_div_assoc',← Finset.sum_div,
    div_mul_eq_mul_div,← Finset.sum_div]
  push_cast
  rw [hc]
  norm_num [a,b]
  ring

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
