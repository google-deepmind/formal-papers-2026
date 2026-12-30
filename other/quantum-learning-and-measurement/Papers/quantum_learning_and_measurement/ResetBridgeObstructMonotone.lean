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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructProduct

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

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}
variable {F : ℝ → Mat n} {a x y z : ℝ}
open Real
open Precision
open scoped Kronecker
variable {L : Set (List ℕ)} {l : List ℕ} {U : Ω → Mat n → ℝ}
variable {ι' ζ : Type} [Fintype ι'] [DecidableEq ι'] [Fintype ζ]

omit [Nonempty n] [Fintype n] [DecidableEq n] in
lemma cut_psd (k i : ℕ) (hx : X.PosSemidef) (hy : Y.PosSemidef) (j : Fin k) :
    (cut k i X Y j).PosSemidef := by
  unfold cut
  split <;> assumption

omit [Nonempty n] [Fintype n] [DecidableEq n] in
lemma cut_le (hx : X.PosSemidef) (hy : Y.PosSemidef) (h : Y ≤ X) (i : Fin k) :
    tensor (cut k i.val X Y) ≤ tensor (cut k (i.val+1) X Y) := by
  let T := cut k (i.val+1) X Y
  have hu : T i = (1:ℂ) • (X-Y) + (1:ℂ) • Y := by simp [T,cut]
  have he := tensor_split T i hu
  have hp : (tensor (Function.update T i (X-Y))).PosSemidef := by
    apply tensor_psd
    intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact Matrix.le_iff.mp h
    rw [Function.update_of_ne hj]
    exact cut_psd _ _ hx hy _
  have ht : Function.update T i Y = cut k i.val X Y := by
    unfold T
    rw [← cut_step, Function.update_idem, cut_same]
  rw [one_smul,one_smul,ht] at he
  exact (le_add_of_nonneg_left hp.nonneg).trans_eq he.symm

omit [Nonempty n] [Fintype n] [DecidableEq n] in
theorem copies_le (hy : Y.PosSemidef) (h : Y ≤ X) (k : ℕ) : copies k Y ≤ copies k X := by
  have hx := Matrix.nonneg_iff_posSemidef.mp (hy.nonneg.trans h)
  have ht (i : ℕ) (hi : i ≤ k) : copies k Y ≤ tensor (cut k i X Y) := by
    induction i with
    | zero => rw [cut_zero]; exact le_rfl
    | succ i ih =>
      exact (ih (by omega)).trans (cut_le hx hy h ⟨i,hi⟩)
  simpa only [cut_last] using! ht k le_rfl

omit [Nonempty n] in
theorem all_joint {E H : Mat n} (he : E.PosSemidef) (hh : tester V H) (hle : E ≤ H) (k : ℕ) :
    _root_.Papers.quantum_learning_and_measurement.Phase.joint V (copies k E) (copies k H - copies
        k E) := by
  refine ⟨copies_psd _ he,Matrix.le_iff.mp (copies_le he hle k),?_⟩
  rw [add_sub_cancel]
  exact hh.normalized k

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
