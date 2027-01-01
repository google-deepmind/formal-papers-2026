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

public import Papers.quantum_learning_and_measurement.ResetBridgeCombBell
public import Papers.quantum_learning_and_measurement.ResetBridgeUnmeasured

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Stack the Kraus operators of a quantum instrument and match its total effect
-/

open Matrix Phase Phase.Metrology QuantumLearning.CombFactor
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker ComplexConjugate

noncomputable section
namespace QuantumLearning.Reset.Ports

variable {P : List Port} {p : Port} {X : Sq P ℂ}

open QuantumLearning.Block.Last

variable {n k Ω : Type} [Fintype n] [DecidableEq n]
  [Fintype k] [DecidableEq k] [Fintype Ω]
  {K W : Ω → k × n → Matrix k n ℂ} {L : Mat n}
  {φ : Ω → Mat n →ₗ[ℂ] Mat k}


/-- `sumEffect` is given by `∑ y, ∑ z, (K y z)ᴴ * K y z`. -/
def sumEffect (K : Ω → k × n → Matrix k n ℂ) :=
  ∑ y, ∑ z, (K y z)ᴴ * K y z

/-- `stack` is given by `Matrix.of fun i j => K i.1.1 (i.1.2.1,i.2) i.1.2.2 j`. -/
def stack (K : Ω → k × n → Matrix k n ℂ) : Matrix ((Ω × k × k) × n) n ℂ :=
  Matrix.of fun i j => K i.1.1 (i.1.2.1,i.2) i.1.2.2 j

/-- `unstack` is given by `Matrix.of fun i j => U ((y,z.1,i),z.2) j`. -/
def unstack (U : Matrix ((Ω × k × k) × n) n ℂ) (y : Ω) (z : k × n) : Matrix k n ℂ :=
  Matrix.of fun i j => U ((y,z.1,i),z.2) j

omit [DecidableEq n] [DecidableEq k] in
theorem stack_gram (K : Ω → k × n → Matrix k n ℂ) :
    (stack K)ᴴ * stack K = sumEffect K := by
  ext i j
  simp only [stack,sumEffect,Matrix.mul_apply,Matrix.sum_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,of_apply]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq k] [Fintype k] [Fintype Ω] in
theorem pad {D : Type} [Fintype D] [Nonempty D] :
    ∃ R : Matrix (D × n) n ℂ, Isometric R := by
  classical
  let d := Classical.arbitrary D
  let R : Matrix (D × n) n ℂ := Matrix.of fun i j => if i = (d,j) then 1 else 0
  refine ⟨R,?_⟩
  unfold Isometric
  ext i j
  simp [R,Matrix.mul_apply,Matrix.one_apply,eq_comm]

omit [Fintype Ω] [Fintype k] [DecidableEq k] [DecidableEq n] in
lemma stack_mul (U : Matrix ((Ω × k × k) × n) n ℂ) (L : Mat n) (y : Ω) (z : k × n) :
    unstack U y z * L = unstack (U*L) y z := by
  ext i j
  rfl

omit [DecidableEq k] in
theorem extend [Nonempty Ω] [Nonempty k] (he : Lᴴ * L = sumEffect K) :
    ∃ W : Ω → k × n → Matrix k n ℂ, sumEffect W = 1 ∧
      ∀ y z, W y z * L = K y z := by
  classical
  classical
  obtain ⟨R,hr⟩ := pad (D:=Ω × k × k) (n:=n)
  obtain ⟨U,hu,he'⟩ := gramIsoEmbedding L (stack K) R hr (he.trans (stack_gram _).symm)
  refine ⟨unstack U,?_,?_⟩
  · rw [← stack_gram]
    exact hu
  · intro y z
    rw [stack_mul,he']
    rfl

end QuantumLearning.Reset.Ports

end

end Papers.quantum_learning_and_measurement
