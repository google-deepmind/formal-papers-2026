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

public import Papers.quantum_learning_and_measurement.UnitaryTester

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Product comparison for individually dominated Choi matrices
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open QuantumLearning.CombFactor
open scoped Kronecker

variable {m : ℕ} {n h : Type} [Fintype n] [DecidableEq n] [Fintype h]
  {K : Matrix h (Slots m n) ℂ}

theorem tensor_difference {ι : Type} (X Y : Fin m → Mat ι)
    (hx : ∀ b, (X b).PosSemidef) (hy : ∀ b, (Y b).PosSemidef)
    (hd : ∀ b, (Y b - X b).PosSemidef) :
    (tensor Y - tensor X).PosSemidef := by
  induction m with
  | zero =>
    have he : Y = X := by ext i; exact Fin.elim0 i
    rw [he,sub_self]
    exact Matrix.PosSemidef.zero
  | succ m ih =>
    let A := fun i : Fin m => X i.succ
    let B := fun i : Fin m => Y i.succ
    let cut := fun i : Fin (m+1) → ι => (i 0, fun t : Fin m => i t.succ)
    have hp := ih A B (fun i => hx i.succ) (fun i => hy i.succ) (fun i => hd i.succ)
    have h := ((hd 0).kronecker (tensor_psd B (fun i => hy i.succ))).add ((hx 0).kronecker hp)
    convert h.submatrix cut using 1
    ext i j
    simp only [tensor,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.kroneckerMap_apply,Matrix.of_apply,cut,A,B]
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ (f := fun b => X b (i b) (j b))]
    ring

theorem tensor_weights {ι : Type} (a : Fin m → ℝ) (X : Fin m → Mat ι) :
    tensor (fun b => a b • X b) = (∏ b, a b) • tensor X := by
  ext i j
  simp [tensor,Complex.real_smul,Finset.prod_mul_distrib]

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
