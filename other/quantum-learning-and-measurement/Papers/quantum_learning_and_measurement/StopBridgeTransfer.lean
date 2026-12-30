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

public import Papers.quantum_learning_and_measurement.UnitaryPureRegion
public import Papers.quantum_learning_and_measurement.UnitaryRecord

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

variable {n H E F J q : Type} [Fintype n] [DecidableEq n] [Fintype H] [Fintype J]
  [Fintype E] [Fintype F] [Fintype q] {m p : ℕ}

/-- A family of transfers with the history kept only for the normalization test. -/
def NormalFamily (W : H → Matrix E (Slots m n) ℂ) : Prop :=
  ∀ C : Fin m → Mat (n × n), (∀ b, Channel (C b)) →
    ∑ a, ((W a)ᴴ * W a * tensor C).trace = 1

theorem NormalFamily.through [DecidableEq E] {W : H → Matrix E (Slots m n) ℂ}
    (hw : NormalFamily W) (U : H → Matrix F E ℂ) (hu : ∀ a, (U a)ᴴ * U a = 1) :
    NormalFamily (fun a => U a * W a) := by
  intro C hc
  refine Eq.trans ?_ (hw C hc)
  refine sum_congr rfl fun a _ => ?_
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (W _)ᴴ, hu,
    Matrix.mul_one]

theorem NormalFamily.split [DecidableEq E] {W : H → Matrix E (Slots m n) ℂ}
    (hw : NormalFamily W) (U : H → J → Matrix F E ℂ)
    (hu : ∀ a, ∑ j, (U a j)ᴴ * U a j = 1) :
    NormalFamily (fun h : H × J => U h.1 h.2 * W h.1) := by
  intro C hc
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (hw C hc)
  refine sum_congr rfl fun a _ => ?_
  simp only [conjTranspose_mul, ← Matrix.mul_assoc]
  simp only [Matrix.mul_assoc (W a)ᴴ (U a _)ᴴ, ← Matrix.trace_sum,
    ← Matrix.sum_mul, ← Matrix.mul_sum, hu, Matrix.mul_one]

theorem NormalFamily.query {W : H → Matrix (n × q) (Slots m n) ℂ}
    (hw : NormalFamily W) :
    NormalFamily (fun a => pureWire (W a)) := by
  intro C hc
  simpa only [pureWire_normalization _ _ (hc 0)] using
    hw (Fin.tail C) (fun j => hc j.succ)

/-- `hidden` is given by `∑ a, pureEffect (W a) w`. -/
def hidden (W : H → Matrix F (Slots m n) ℂ) (w : F) : Mat (Slots m n) :=
  ∑ a, pureEffect (W a) w

omit [DecidableEq n] [Fintype F] in
theorem hidden_law (W : H → Matrix F (Slots m n) ℂ) (U : (Fin p → ℝ) → Mat n)
    (θ : Fin p → ℝ) (w : F) :
    outputLaw (hidden W) U θ w =
      ∑ a, ‖(W a *ᵥ productKet m (U θ)) w‖ ^ 2 := by
  rw [outputLaw,product_outer,hidden,rp,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  exact sum_congr rfl fun a _ => pureEffect_eval _ _ _

theorem NormalFamily.tester {W : H → Matrix F (Slots m n) ℂ} (hw : NormalFamily W) :
    JointTester (hidden W) := by
  refine ⟨fun w => Matrix.posSemidef_sum _ (fun a _ => pureEffect_positive (W a) w),
    fun C hc => ?_⟩
  simp only [hidden]
  rw [sum_comm]
  simp only [pureEffect_sum, Matrix.sum_mul, Matrix.trace_sum, hw C hc]

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
