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

public import Papers.quantum_learning_and_measurement.CombFactorFeasible

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Compactness of the tester normalizations

Each preceding constraint is recovered by taking a principal block
and then the partial trace. Positive port dimensions ensure that such
a block always exists.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open scoped Matrix.Norms.Elementwise Kronecker

variable {A B : Type}

/-- `principal` is given by `M.submatrix (fun i => (b,i)) (fun j => (b,j))`. -/
def principal (b : B) (M : Matrix (B × A) (B × A) ℂ) : Matrix A A ℂ :=
  M.submatrix (fun i => (b,i)) (fun j => (b,j))

theorem principal_carry [DecidableEq B] (b : B) (K : Matrix A A ℂ) :
    principal b (carry B K) = K := by
  ext i j
  simp [principal, carry]

theorem continuous_principal (b : B) :
    Continuous (principal (A := A) b) :=
  continuous_id.matrix_submatrix _ _

theorem continuous_carry (B A : Type) [DecidableEq B] :
    Continuous (carry B : Matrix A A ℂ → Matrix (B × A) (B × A) ℂ) := by
  apply continuous_matrix
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp only [carry, kronecker_apply]
  exact continuous_const.mul (continuous_id.matrix_elem j l)

theorem continuous_traceOut (B A : Type) [Fintype B] :
    Continuous (traceOut : Matrix (B × A) (B × A) ℂ → Matrix A A ℂ) := by
  apply continuous_matrix
  intro i j
  simp only [traceOut, of_apply]
  exact continuous_finsetSum _ fun b _ => continuous_id.matrix_elem (b,i) (b,j)

theorem feasible_step {p : Port} (b : p.output) (F : Sq (p :: P) ℂ) :
    Feasible (p :: P) F ↔ (principal b F).PosSemidef ∧
      F = carry p.output (principal b F) ∧ Feasible P (traceOut (principal b F)) := by
  constructor
  · rintro ⟨K,hk,rfl,hp⟩
    rw [principal_carry]
    exact ⟨hk,rfl,hp⟩
  · rintro ⟨hk,he,hp⟩
    exact ⟨_,hk,he,hp⟩

theorem feasible_closed (ho : outputDim P ≠ 0) : IsClosed {F | Feasible P F} := by
  induction P with
  | nil =>
    simp only [Feasible]
    exact isClosed_eq continuous_id continuous_const
  | cons p P ih =>
    have hd : outputDim (p :: P) = Fintype.card p.output * outputDim P := rfl
    rw [hd] at ho
    obtain ⟨hb,hP⟩ := mul_ne_zero_iff.mp ho
    obtain ⟨b⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hb)
    let s := principal (A := p.input × history P) b
    have hs : Continuous s := continuous_principal b
    simp only [feasible_step b, Set.ofPred_and]
    exact (isClosed_setOfPred_posSemidef.preimage hs).inter
      ((isClosed_eq continuous_id ((continuous_carry _ _).comp hs)).inter
        ((ih hP).preimage ((continuous_traceOut _ _).comp hs)))

theorem testers_compact (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) :
    IsCompact (testers P) := by
  have h : IsClosed (testers P) := by
    rw [show testers P = {F | Feasible P F} from Set.ext fun _ => tester_iff_feasible ha]
    exact feasible_closed ho
  apply (isCompact_closedBall (0 : Sq P ℂ) (outputDim P : ℝ)).of_isClosed_subset h
  intro F hF
  simpa using testers_bounded F hF

end QuantumLearning.CombFactor

end

end Papers.quantum_learning_and_measurement
