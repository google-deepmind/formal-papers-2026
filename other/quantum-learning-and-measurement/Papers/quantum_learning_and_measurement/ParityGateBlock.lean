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

public import Papers.quantum_learning_and_measurement.ParityGateSigned
public import Papers.quantum_learning_and_measurement.ParityGateTrace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positive matrices dominating either sign of the gate contrast
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

/-- `b` is given by `(2+Real.sqrt 2)/4`. -/
def b : ℝ := (2+Real.sqrt 2)/4
/-- `upper` is given by `(1/8:ℂ) • ((1/2:ℂ) • pureChoi raysP + (1/2:ℂ) • pureChoi raysM + pureChoi
ix + pureChoi zy + (Real.sqrt 2:ℂ) • (pureChoi xi + pureChoi yz) - cross xi yz - cross yz xi)`. -/
def upper : Mat Space :=
  (1/8:ℂ) • ((1/2:ℂ) • pureChoi raysP + (1/2:ℂ) • pureChoi raysM +
    pureChoi ix + pureChoi zy + (Real.sqrt 2:ℂ) • (pureChoi xi + pureChoi yz) -
    cross xi yz - cross yz xi)
/-- `earlier` is given by `(1/8:ℂ) • ((1+(Real.sqrt 2:ℂ)) • (pureChoi (wire X) + pureChoi (wire
Y)) + pureChoi (wire 1) + pureChoi (wire Z))`. -/
def earlier : Mat Port :=
  (1/8:ℂ) • ((1+(Real.sqrt 2:ℂ)) • (pureChoi (wire X) + pureChoi (wire Y)) +
    pureChoi (wire 1) + pureChoi (wire Z))

/-- `block` is given by `(s:ℂ) • pureChoi xi + (t:ℂ) • pureChoi yz - cross xi yz - cross yz xi`.
-/
def block (s t : ℝ) := (s:ℂ) • pureChoi xi + (t:ℂ) • pureChoi yz - cross xi yz - cross yz xi

lemma one_block {s t : ℝ} (h : s * t = 1) :
    block s t = (t:ℂ) • pureChoi ((s:ℂ) • xi - yz) := by
  have he : (s:ℂ)*t=1 := by exact_mod_cast h
  ext i j
  simp only [block,pureChoi,cross_apply,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,star_sub,star_mul,
    Complex.star_def,Complex.conj_ofReal]
  linear_combination (-s*xi i*conj (xi j)+xi i*conj (yz j)+yz i*conj (xi j))*he

lemma price_pos : 0 < b := by unfold b; positivity

lemma factors : (Real.sqrt 2+1)*(Real.sqrt 2-1) = 1 ∧ 0 ≤ Real.sqrt 2-1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  exact ⟨by linarith,by nlinarith only [h,Real.sqrt_nonneg 2]⟩

lemma block_pos {s t : ℝ} (h : s * t = 1) (ht : 0 ≤ t) : (block s t).PosSemidef := by
  rw [one_block h]
  exact (pure_pos _).smul (show (0:ℂ) ≤ t by exact_mod_cast ht)

end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
