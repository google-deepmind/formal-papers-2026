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

public import Papers.quantum_learning_and_measurement.ResetBridgePortPulse

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Compete

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}

/-- `turn` is given by `Complex.exp (t * Complex.I)`. -/
def turn (t : ℝ) := Complex.exp (t * Complex.I)

lemma turn_unit (t : ℝ) : turn t * conj (turn t) = 1 := by
  rw [turn,← Complex.exp_conj, map_mul, Complex.conj_ofReal,Complex.conj_I,
    mul_neg,Complex.exp_neg,mul_inv_cancel₀ (Complex.exp_ne_zero _)]

omit [Fintype n] [DecidableEq n] [Nonempty n] in
lemma turn_smul (t : ℝ) (X : Mat n) :
    turn t • X = (Real.cos t) • X + (Real.sin t) • (Complex.I • X) := by
  rw [turn,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,add_smul,
    mul_smul,Complex.coe_smul,Complex.coe_smul]

omit [Fintype n] [DecidableEq n] [Nonempty n] in
lemma turn_star (t : ℝ) (X : Mat n) :
    conj (turn t) • X = (Real.cos t) • X + (Real.sin t) • ((-Complex.I) • X) := by
  rw [turn,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,map_add,map_mul,
    Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I,add_smul,mul_smul,
    Complex.coe_smul,Complex.coe_smul]

/-- `send` is given by `(Fintype.card O : ℝ) • pulse i j B U (turn t)`. -/
def send (i j : O) (B U : Mat n) (t : ℝ) :=
  (Fintype.card O : ℝ) • pulse i j B U (turn t)

omit [Fintype n] [Nonempty n] in
theorem send_coeff (i j : O) (B U : Mat n) (L : Mat (O × n) →ₗ[ℝ] ℝ) :
    ∃ a x y, ∀ t, L (send i j B U t) = wave a x y t := by
  let r : ℝ := Fintype.card O
  let K := chord i j U
  refine ⟨r * (L (atom i i ⊗ₖ (1-B)) + L (atom j j ⊗ₖ B)),
    r * (L K + L Kᴴ), r * (L ((-Complex.I) • K) + L (Complex.I • Kᴴ)), fun t => ?_⟩
  simp only [send,pulse,turn_star,turn_smul,map_add,map_smul,smul_eq_mul,wave,r,K]
  ring

omit [Fintype n] [Nonempty n] in
theorem send_fold (h : i ≠ j) (B U : Mat n) (t : ℝ) :
    traceOut (send i j B U t) = (Fintype.card O:ℂ) • (1:Mat n) := by
  rw [send,← Complex.coe_smul,Complex.ofReal_natCast,traceOut_smul,pulse_fold h]

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
