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

public import Papers.quantum_learning_and_measurement.OrderPairState

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Every constructed total is normalized on independently assigned channels
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {n : Type} [Fintype n] [DecidableEq n] {F : CM}

theorem prepared_test {v : n → ℂ} (hv : Prepared v) (M : Mat n)
    (hM : ∀ i, M i i = 1) :
    ((diagonal v)ᴴ * diagonal v * M).trace = 1 := by
  rw [diagonal_conjTranspose,diagonal_mul_diagonal,Matrix.trace]
  simp only [Matrix.diag_apply,diagonal_mul,hM, mul_one]
  exact hv

theorem norm_parallel {B : CM} (p : Parallel B) :
    Normal (Bᴴ * B) ∧ Diag (Bᴴ * B) := by
  obtain ⟨v,hv,rfl⟩ := p
  refine ⟨(normal_iff _).2 (fun x y z _ _ _ => prepared_test hv _ (state_diag x y z)),?_⟩
  rw [diagonal_conjTranspose,diagonal_mul_diagonal]
  exact fun i j h => diagonal_apply_ne _ h

theorem norm_last {B : Matrix Lab Ix ℂ} (p : HasLast B) :
    Normal (Bᴴ * B) ∧ Last (Bᴴ * B) := by
  obtain ⟨v,U,hv,hu,rfl⟩ := p
  refine ⟨(normal_iff _).2 ?_,routed_final _⟩
  intro x y z _ _ _
  rw [eval_layers (F:=(lastRows v U)ᴴ * lastRows v U) (routed_final _),rows_layers hu]
  exact prepared_test hv _ (pair_diag x y)

theorem normal_orbit (h : Normal F) : Normal (orbit F) := by
  rw [normal_iff] at h ⊢
  intro x y z hx hy hz
  have he (A B C : CM) :
      eval3 ((1/3:ℂ) • (A+B+C)) x y z =
        (1/3) * (eval3 A x y z + eval3 B x y z + eval3 C x y z) := by
    simp only [eval3,Matrix.smul_mul,Matrix.add_mul,trace_smul,trace_add,smul_eq_mul]
  rw [orbit,he,eval_turn,eval_turn,eval_turn,h _ _ _ hx hy hz,h _ _ _ hy hz hx,
    h _ _ _ hz hx hy]
  norm_num

theorem norm_choice {B : Matrix (Fin 3 × Lab) Ix ℂ} (p : HasChoice B) :
    Normal (Bᴴ * B) := by
  obtain ⟨L,hL,rfl⟩ := p
  rw [superpose_gram]
  exact normal_orbit (norm_last hL).1

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
