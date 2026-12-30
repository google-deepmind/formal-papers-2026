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

public import Papers.quantum_learning_and_measurement.StopBridgeRealArms

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle
open WordFamily StopTail StopHull Prices

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Real
variable {G : Grid n} {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

variable {B : Multiset ℕ} {flex : Bool}
  {α : Type} [Fintype α] [DecidableEq α] {X : ℝ → Mat α}

open Qubit
namespace Rotation
variable {r s u z : ℝ}


/-- `cx` is given by `Real.cos (θ/2)*x - Real.sin (θ/2)*y`. -/
def cx (θ x y : ℝ) := Real.cos (θ/2)*x - Real.sin (θ/2)*y
/-- `cy` is given by `Real.cos (θ/2)*y + Real.sin (θ/2)*x`. -/
def cy (θ x y : ℝ) := Real.cos (θ/2)*y + Real.sin (θ/2)*x

theorem radial (θ x y : ℝ) : cx θ x y ^ 2 + cy θ x y ^ 2 = x^2+y^2 := by
  unfold cx cy
  linear_combination (x^2+y^2) * Real.sin_sq_add_cos_sq (θ/2)

theorem amplitude (θ x y : ℝ) :
    (cx θ x y : ℂ) - Complex.I * cy θ x y =
    ((x : ℂ) - Complex.I*y) * ((Real.cos (θ/2) : ℂ) - Complex.I * (Real.sin (θ/2) : ℂ)) := by
  unfold cx cy
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem cross_term (θ x y : ℝ) :
    (((x : ℂ) - Complex.I*y)^2/2) * factor θ false =
      ((cx θ x y : ℂ) - Complex.I * cy θ x y)^2/2 := by
  rw [amplitude,half_factor]
  ring

theorem dual_term (θ x y : ℝ) :
    (((x : ℂ) + Complex.I*y)^2/2) * conj (factor θ false) =
      ((cx θ x y : ℂ) + Complex.I * cy θ x y)^2/2 := by
  simpa only [map_mul,map_div₀,map_ofNat,map_pow,map_sub,Complex.conj_ofReal,Complex.conj_I,
    neg_mul,sub_neg_eq_add] using congrArg (conj : ℂ → ℂ) (cross_term θ x y)

theorem rotate (θ x y : ℝ) :
    Repeat.gate.step leg (ray x y) (Unitary.matrix (Repeat.gate.U θ)) =
      ray (cx θ x y) (cy θ x y) := by
  ext i j
  rw [Gate.step_unitary,coefficient,ray_entry,ray_entry]
  by_cases h : i = j
  · subst j
    rw [factor_unit,mul_one,ite_eq_left rfl,ite_eq_left rfl,← Complex.ofReal_pow,
      ← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add,
      ← Complex.ofReal_add,radial]
  have he : factor θ true = 1 := rfl
  cases i <;> cases j <;> try contradiction
  · simp only [Bool.false_eq_true,ite_false,neg_mul,← sub_eq_add_neg,he,
      map_one,one_mul,cross_term]
  · simp only [ite_eq_right h,ite_true,he,mul_one,dual_term]

end Rotation
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
