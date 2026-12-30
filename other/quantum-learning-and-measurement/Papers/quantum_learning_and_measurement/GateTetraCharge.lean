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

public import Papers.quantum_learning_and_measurement.GateTetraMajorant

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The price of the majorant is independent of the sequential tester
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


variable {H : Mat Space}

lemma pair_pure (H : Mat Space) (x : Vector) :
    (H * pure x).trace.re = form H x x := by
  rw [pure,trace_outer,form]

lemma form_diff (hp : H.PosSemidef) (x y : Vector) (t : ℝ) :
    form H (y - (t:ℂ) • x) (y - (t:ℂ) • x) =
      form H y y + t^2 * form H x x - 2*t * form H x y := by
  rw [form_sub,form_smul,form_symm hp _ y,form_symm hp _ x,form_sub,form_sub,
    form_smul,form_smul,form_symm hp y x]
  ring

lemma price_loss (h : Ordered H) (g : Label) :
    (H * loss g wrong).trace.re =
    wrong⁻¹ + wrong - 2 * form H unit (both g) := by
  rw [loss,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul,
    pair_pure,form_diff h.positive,h.reference,h.normal]
  have ht := weights.1.ne'
  field_simp

lemma price_residue (h : Ordered H) (g : Label) :
    (H * residue g).trace.re =
    2 + 2 * form H unit (both g) + (2*a)^2 -
        4*a * (form H unit (first g) + form H unit (second g)) := by
  rw [residue,pair_pure,form_diff h.positive,form_add,
    form_symm h.positive (first g + second g) (first g),
    form_symm h.positive (first g + second g) (second g),
    form_add,form_add,form_symm h.positive (first g) (second g),
    (h.step g).1,(h.step g).2,h.reference,h.cross,form_add]
  ring

lemma price_all (h : Ordered H) :
    (H * book).trace.re = 4*wrong⁻¹-4*b := by
  have hr : (right-wrong:ℝ) + (4:ℝ) * (wrong⁻¹ + wrong) +
      4 * (2 + (2*a)^2) - 4*a*(4*a+4*a) = 4*wrong⁻¹-4*b := by
    unfold right wrong b
    ring
  simp only [book,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sum,trace_add,trace_smul,
    trace_sum,smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul,Complex.re_sum,pair_pure,
    h.reference,price_loss h,price_residue h]
  simp only [h.reference,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← form_sum,first_mean,second_mean,form_smul,Finset.sum_const,
    Finset.card_univ,Label,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  linarith only [hr]

lemma price_scalar : 4*wrong⁻¹-4*b = 4*optimum*slack := by
  have h : right + 3 * wrong = 4*b := by unfold right wrong; ring
  unfold slack
  linear_combination -ideal - h

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
