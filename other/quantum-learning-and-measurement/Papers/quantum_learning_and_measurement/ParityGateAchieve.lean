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

public import Papers.quantum_learning_and_measurement.ParityGateRepeat

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A sharp one-pair correlation gives an attaining circuit for every list length
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

variable {n : ℕ}

/-- `Recipe.score` is given by `∑ k, (sign k:ℂ) * R.signed k`. -/
def Recipe.score (R : Recipe) := ∑ k, (sign k:ℂ) * R.signed k

lemma result_sign (p : Report n) (a : Assignment n) :
    correlation p a = (recordMean p a).re := by
  simp [correlation,recordMean,Complex.mul_re]

theorem product_win (R : Recipe) (n : ℕ) :
    ∃ p : Report n, runLab p ∧ bias p = (R.score^n).re / 8^n := by
  obtain ⟨p,hp,hm⟩ := repeat_pairs (n:=n) R Finset.univ (fun _ => .fresh)
    (fun _ _ => rfl) false (fun _ => 1)
  have hr : runLab p := by
    unfold coin at hp
    simpa [runLab,straight] using hp
  refine ⟨p,hr,?_⟩
  have ha (a : Assignment n) : truth a * correlation p a =
      (∏ i, (sign (a i):ℂ)*R.signed (a i)).re := by
    rw [result_sign,hm,Finset.prod_mul_distrib,← Complex.ofReal_prod]
    simp only [truth,bitSign,Bool.false_eq_true,ite_false,Complex.ofReal_one,one_mul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have he : (∏ _i : Fin n, ∑ k, (sign k:ℂ) * R.signed k) = R.score^n := by
    simp [Recipe.score]
  rw [Fintype.prod_sum (κ:=fun _ : Fin n => Label) (fun _ k => (sign k:ℂ)*R.signed k)] at he
  simp only [bias,ha,← Complex.re_sum,he]

theorem achieve (R : Recipe) (h : R.score = 8 * (b : ℂ)) (n : ℕ) :
    ∃ p : Report n, runLab p ∧ win p = ceiling n := by
  obtain ⟨p,hp,he⟩ := product_win R n
  refine ⟨p,hp,?_⟩
  have hn : (8:ℝ)^n ≠ 0 := by positivity
  rw [h,← Complex.ofReal_ofNat (n:=8),← Complex.ofReal_mul,
    ← Complex.ofReal_pow,Complex.ofReal_re,mul_pow,mul_div_cancel_left₀ _ hn] at he
  have ha := (circuit_upper hp).1
  rw [he] at ha
  unfold ceiling
  linarith only [ha]

end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
