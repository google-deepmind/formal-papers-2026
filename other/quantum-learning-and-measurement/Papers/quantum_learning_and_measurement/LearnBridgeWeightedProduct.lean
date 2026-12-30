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

public import Papers.quantum_learning_and_measurement.LearnBridgeProgram
public import Papers.quantum_learning_and_measurement.LearnBridgeOrderedProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Identifying the leading coefficient as a complex rectangle integral
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series Volterra Mesh ProductTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x a : ℝ} {m n k : ℕ}
variable {M : Bath E a} {f : ℝ → ℝ} {j : Fin 3} {l r T : ℝ}
variable {p q : ℕ} {J : Letters n} {s : Fin n → Bool}
  {g : Fin n → ℝ → ℝ}

/-- `factors` is given by `fun i => weighted M (J i) (g i)`. -/
def factors (M : Bath E a) (J : Letters n) (g : Fin n → ℝ → ℝ) :=
  fun i => weighted M (J i) (g i)

omit [CompleteSpace E] in
theorem factors_integrable (M : Bath E a) (J : Letters n) (hg : Legal g)
    (T : ℝ) (r : Cells n m) (i : Fin n) :
    IntegrableOn (factors M J g i) (cell T (r i)) :=
  Generator.local_integrable (weighted_generator M (J i) (show Envelope (g i) from hg i)) _ _

omit [CompleteSpace E] in
theorem product_on_box (M : Bath E a) (J : Letters n) (hg : Legal g)
    (T : ℝ) (r : Cells n m) : IntegrableOn (product (factors M J g)) (box T r) := by
  rw [IntegrableOn, box, volume_pi, Measure.restrict_pi_pi]
  exact product_integrable (factors_integrable M J hg T r)

theorem lead_integral (M : Bath E a) (J : Letters n) {r : Cells n m} (hs : Compatible s r)
    (hT : 0 < T) (hg : Legal g) :
    lead (program M J s hT r hg) = ∫ x in box T r, product (factors M J g) x := by
  rw [program_lead M J hs, box, volume_pi, Measure.restrict_pi_pi]
  exact (product_integral (factors_integrable M J hg T r)).symm

omit [CompleteSpace E] in
theorem weighted_action (M : Bath E a) (J : Letters n) (g : Fin n → ℝ → ℝ)
    (x : Times n) (w : E) :
    product (factors M J g) x w = (test g x : ℂ) • act (M.couplings J) w x := by
  induction n with
  | zero => simp [product, test, act]
  | succ n ih =>
    rw [product_succ, act, test, Fin.prod_univ_succ, Complex.ofReal_mul]
    change (g 0 (x 0) : ℂ) • M.field (J 0) (x 0)
      (product (factors M (Fin.tail J) (Fin.tail g)) (Fin.tail x) w) = _
    rw [ih (Fin.tail J) (Fin.tail g) (Fin.tail x), map_smul, smul_smul]
    rfl

omit [CompleteSpace E] in
theorem weighted_expect (M : Bath E a) (J : Letters n) (g : Fin n → ℝ → ℝ) (x : Times n) :
    expect M.e (product (factors M J g) x) =
      amp (M.couplings J) M.e M.e x * test g x := by
  rw [expect_apply, weighted_action, inner_smul_right, mul_comm]
  rfl


end QuantumLearning.Control.Probe
end

end Papers.quantum_learning_and_measurement
