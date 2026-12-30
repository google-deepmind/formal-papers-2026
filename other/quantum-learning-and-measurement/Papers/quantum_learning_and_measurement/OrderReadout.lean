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

public import Papers.quantum_learning_and_measurement.OrderDerivative
public import Papers.quantum_learning_and_measurement.ResetBridgeCombStack

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A final measurement on a laboratory output of any dimension
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


open QuantumLearning.CombFactor
open scoped Matrix.Norms.L2Operator

variable {n k r Ω : Type} [Fintype n] [Fintype k] [Fintype Ω] [Fintype r]

theorem square_factor {M : Mat n} (h : M.PosSemidef) :
    ∃ L : Mat n, Lᴴ*L = M := by
  classical
  obtain ⟨S,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [star_eq_conjTranspose] at e
  exact ⟨S,e.symm⟩

/-- `listMatrix` is given by `Matrix.of fun i j => K i.1 i.2 j`. -/
def listMatrix (K : Ω → Matrix r n ℂ) : Matrix (Ω × r) n ℂ :=
  Matrix.of fun i j => K i.1 i.2 j

omit [Fintype n] in
theorem list_gram (K : Ω → Matrix r n ℂ) :
    (listMatrix K)ᴴ * listMatrix K = ∑ i, (K i)ᴴ * K i := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,
    Fintype.sum_prod_type,listMatrix,Matrix.of_apply]

omit [Fintype n] [Fintype r] [Fintype Ω] in
theorem list_action (K : Ω → Matrix r k ℂ) (B : Matrix k n ℂ) :
    listMatrix K * B = listMatrix (fun y => K y * B) := rfl

/-- `splitRows` is given by `Matrix.of fun i j => K (y,i) j`. -/
def splitRows (K : Matrix (Ω × r) k ℂ) (y : Ω) : Matrix r k ℂ :=
  Matrix.of fun i j => K (y,i) j

omit [Fintype n] [Fintype Ω] [Fintype r] in
theorem split_action (U : Matrix (Ω × r) k ℂ) (B : Matrix k n ℂ)
    (Y : Ω → Matrix r n ℂ) (h : U * B = listMatrix Y) (y : Ω) :
    splitRows U y * B = Y y := by
  change splitRows (U * B) y = Y y
  rw [h]
  rfl

theorem detector_pad [Nonempty Ω] [DecidableEq k] :
    ∃ R : Matrix (Ω × (n ⊕ k)) k ℂ, Isometric R := by
  classical
  obtain ⟨D,hD⟩ := QuantumLearning.Reset.Ports.pad (D:=Ω) (n:=k)
  let K := fun y => Matrix.fromRows (0 : Matrix n k ℂ) (splitRows D y)
  refine ⟨listMatrix K,?_⟩
  rw [Isometric,list_gram]
  simp only [K,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows,conjTranspose_zero,Matrix.zero_mul,zero_add, ← list_gram]
  exact hD

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
