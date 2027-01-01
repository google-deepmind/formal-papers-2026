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

public import Papers.quantum_learning_and_measurement.GateTetraSeparation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common positive majorant for the four two-call Choi matrices
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- `pure` is given by `vecMulVec x (star x)`. -/
def pure (x : Vector) : Mat Space := vecMulVec x (star x)

lemma pure_pos (x : Vector) : (pure x).PosSemidef :=
  posSemidef_vecMulVec_self_star _

/-- `loss` is given by `((t⁻¹:ℝ):ℂ) • pure (both g - (t:ℂ) • unit)`. -/
def loss (g : Label) (t : ℝ) : Mat Space :=
  ((t⁻¹:ℝ):ℂ) • pure (both g - (t:ℂ) • unit)

/-- `residue` is given by `pure (first g + second g - (↑(2*a:ℝ):ℂ) • unit)`. -/
def residue (g : Label) : Mat Space :=
  pure (first g + second g - (↑(2*a:ℝ):ℂ) • unit)

/-- `slack` is given by `wrong⁻¹ - right⁻¹`. -/
def slack : ℝ := wrong⁻¹ - right⁻¹

lemma slack_positive : 0 < slack :=
  sub_pos.mpr (by simpa only [one_div] using one_div_lt_one_div_of_lt weights.1 weights.2)

lemma loss_pos (g : Label) {t : ℝ} (ht : 0 < t) : (loss g t).PosSemidef :=
  (pure_pos _).smul (by positivity)

lemma exchange (g : Label) :
    loss g wrong + ((↑(right-wrong : ℝ)):ℂ) • pure unit =
    loss g right + (slack:ℂ) • pure (both g) := by
  have ht : (wrong:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr weights.1.ne'
  have hr : (right:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (weights.1.trans weights.2).ne'
  ext i j
  simp only [loss,pure,slack,vecMulVec,of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Pi.sub_apply,Pi.smul_apply,Pi.star_apply,star_sub,star_mul,Complex.star_def,
    Complex.conj_ofReal,Complex.ofReal_sub,Complex.ofReal_inv]
  field_simp
  ring

/-- `book` is given by `((↑(right-wrong : ℝ)):ℂ) • pure unit + (∑ g, loss g wrong) + ∑ g, residue
g`. -/
def book : Mat Space :=
  ((↑(right-wrong : ℝ)):ℂ) • pure unit + (∑ g, loss g wrong) + ∑ g, residue g

lemma book_dominates (g : Label) : (slack:ℂ) • pure (both g) ≤ book := by
  have h₁ : loss g wrong ≤ ∑ j, loss j wrong :=
    Finset.single_le_sum (f:=fun j => loss j wrong)
      (fun j _ => (loss_pos j weights.1).nonneg) (Finset.mem_univ g)
  have h₂ : 0 ≤ ∑ j, residue j :=
    Finset.sum_nonneg (fun j _ => (pure_pos _).nonneg)
  unfold book
  apply le_trans _ (le_add_of_nonneg_right h₂)
  rw [add_comm]
  apply le_trans _ (add_le_add_left h₁ _)
  rw [exchange]
  exact le_add_of_nonneg_left (loss_pos _ (weights.1.trans weights.2)).nonneg

lemma book_pos : book.PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  exact le_trans ((pure_pos _).smul (show (0:ℂ) ≤ (slack:ℂ) by exact_mod_cast
      slack_positive.le)).nonneg
    (book_dominates 0)

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
