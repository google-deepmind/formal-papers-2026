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

public import Papers.quantum_learning_and_measurement.WordSpectralRepetition

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# All output density entries from a purified response
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
    QuantumLearning.GatePair Real

variable {m : ℕ} {n q d : Type} [Fintype n] [DecidableEq n] [Fintype q] [Fintype d]
  {U V : Mat n} {A : Matrix q (Slots m n) ℂ}
variable {k : Type} [Fintype k]

/-- `marginal` is given by `Matrix.of fun i j => ∑ k, M (i,k) (j,k)`. -/
def marginal (M : Mat (q × d)) : Mat q :=
  Matrix.of fun i j => ∑ k, M (i,k) (j,k)

/-- `projector` is given by `vecMulVec x.ofLp (star x.ofLp)`. -/
def projector (x : Ket q) : Mat q := vecMulVec x.ofLp (star x.ofLp)

omit [Fintype q] in
lemma marginal_tensor (x : Ket q) {z : Ket d} (h : ‖z‖ = 1) :
    marginal (projector (tensorKet x z)) = projector x := by
  have hh := of_norm h
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,
    Complex.star_def] at hh
  ext i j
  simp only [marginal,projector,vecMulVec_apply,tensorKet,Matrix.of_apply,WithLp.ofLp_toLp,
    Pi.star_apply,Complex.star_def,map_mul]
  calc
    _ = x i * conj (x j) * ∑ k, z k * conj (z k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hh,mul_one]

lemma marginal_trace (M : Mat (q × d)) : (marginal M).trace = M.trace := by
  simp only [trace,diag_apply,marginal,of_apply,Fintype.sum_prod_type]

/-- `operators` is given by `∑ i, L i * C * (L i)ᴴ`. -/
def operators (L : d → Matrix q k ℂ) (C : Mat k) := ∑ i, L i * C * (L i)ᴴ

/-- `stack` is given by `Matrix.of fun ij l => L ij.2 ij.1 l`. -/
def stack (L : d → Matrix q k ℂ) : Matrix (q × d) k ℂ :=
  Matrix.of fun ij l => L ij.2 ij.1 l

omit [Fintype q] in
lemma stacked (L : d → Matrix q k ℂ) (C : Mat k) :
    marginal (stack L * C * (stack L)ᴴ) = operators L C := by
  ext i j
  simp only [marginal,stack,of_apply,Matrix.mul_apply,conjTranspose_apply,
    operators,Matrix.sum_apply]

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
