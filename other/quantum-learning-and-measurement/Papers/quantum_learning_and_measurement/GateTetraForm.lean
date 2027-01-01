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

public import Papers.quantum_learning_and_measurement.GateTetraGram

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Real pairings and a weighted upper bound
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- Abbreviation for `Space → ℂ`. -/
abbrev Vector := Space → ℂ
/-- `form` is given by `(star x ⬝ᵥ H *ᵥ y).re`. -/
def form (H : Mat Space) (x y : Vector) := (star x ⬝ᵥ H *ᵥ y).re

variable {H : Mat Space}

lemma form_nonneg (hp : H.PosSemidef) (x : Vector) : 0 ≤ form H x x :=
  (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg x)).1

lemma form_symm (hp : H.PosSemidef) (x y : Vector) : form H x y = form H y x := by
  simp only [form]
  rw [← trace_outer,← trace_outer,← Complex.conj_re (H * _).trace,← Complex.star_def,
      ← trace_conjTranspose,
    conjTranspose_mul,hp.isHermitian.eq,trace_mul_comm]
  simp

lemma form_add (H : Mat Space) (x y z : Vector) :
    form H x (y+z) = form H x y + form H x z := by
  rw [form,form,form,mulVec_add,dotProduct_add,Complex.add_re]

lemma form_sub (H : Mat Space) (x y z : Vector) :
    form H x (y-z) = form H x y - form H x z := by
  rw [form,form,form,mulVec_sub,dotProduct_sub,Complex.sub_re]

lemma form_smul (H : Mat Space) (x y : Vector) (t : ℝ) :
    form H x ((t:ℂ) • y) = t * form H x y := by
  rw [form,form,mulVec_smul,dotProduct_smul,smul_eq_mul,Complex.re_ofReal_mul]

lemma form_sum (H : Mat Space) (x : Vector) (y : Label → Vector) :
    form H x (∑ g, y g) = ∑ g, form H x (y g) := by
  simp only [Label,Fin.sum_univ_four,form_add]

lemma sum_form (F : Label → Mat Space) (x y : Vector) :
    form (∑ g, F g) x y = ∑ g, form (F g) x y := by
  simp only [Label,Fin.sum_univ_four,form,add_mulVec,dotProduct_add,Complex.add_re]

lemma young (hp : H.PosSemidef) (x y : Vector) (t : ℝ) :
    2 * t * form H x y ≤ t^2 * form H x x + form H y y := by
  have hs := form_nonneg hp (y - (t:ℂ) • x)
  rw [form_sub,form_smul,form_symm hp _ y,form_symm hp _ x,form_sub,form_sub,
    form_smul,form_smul,form_symm hp y x] at hs
  linarith

lemma young_div (hp : H.PosSemidef) (x y : Vector) (t : ℝ) (ht : 0 < t) :
    2 * form H x y ≤ t * form H x x + form H y y / t := by
  rw [add_comm (t * _),← sub_le_iff_le_add, le_div_iff₀ ht]
  linarith [young hp x y t]

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
