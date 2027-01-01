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

public import Papers.quantum_learning_and_measurement.OrderSplit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A normalized preparation with a prescribed diagonal total
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


open QuantumLearning.CombFactor

variable {n : Type} [Fintype n] [DecidableEq n]
/-- `Prepared` is given by `(∑ i, conj (v i)*v i) = 1`. -/
def Prepared (v : n → ℂ) := (∑ i, conj (v i)*v i) = 1

theorem matrix_normal (M : Mat n) (p : M.PosSemidef) (ht : M.trace = 1)
    (hd : ∀ i j, i ≠ j → M i j = 0) :
    ∃ v : n → ℂ, Prepared v ∧ (diagonal v)ᴴ * diagonal v = M := by
  classical
  let v := fun i => (Real.sqrt (M i i).re : ℂ)
  have h (i : n) : conj (v i)*v i = M i i := by
    have hi : 0 ≤ (M i i).re ∧ 0 = (M i i).im := Complex.nonneg_iff.mp p.diag_nonneg
    rw [show v i = (Real.sqrt (M i i).re:ℂ) from rfl,
      Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt hi.1]
    exact Complex.ext rfl hi.2
  refine ⟨v,?_,?_⟩
  · rw [Prepared]
    simp_rw [h]
    exact ht
  · ext i j
    rw [diagonal_conjTranspose,diagonal_mul_diagonal]
    by_cases e : i = j
    · subst j
      rw [diagonal_apply_eq]
      exact h i
    · rw [diagonal_apply_ne _ e, hd i j e]

theorem norm_fixed {a b c : ℝ} {t : ℂ} (q : Slice a b c ‖t‖) :
    (shape false a b c t).trace = 1 := by
  rw [← trace_layers, layer_form,trace_diagonal,Fin.sum_univ_four]
  simp only [Matrix.cons_val]
  have ht := congrArg (fun x : ℝ => (x:ℂ)) q.trace
  push_cast at ht
  linear_combination 2*ht

theorem choose_first {F : CM} (hs : F ∈ fixSet) :
    ∃ v : PairIx → ℂ, Prepared v ∧ (diagonal v)ᴴ * diagonal v = layers F := by
  obtain ⟨a,b,c,t,q,rfl⟩ := hs
  apply matrix_normal
  · exact Matrix.posSemidef_sum _ (fun z _ => (slice_complex q).submatrix (place z))
  · rw [trace_layers]
    exact norm_fixed q
  · intro i j ne
    rw [layer_form]
    exact diagonal_apply_ne _ ne

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
