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

public import Papers.quantum_learning_and_measurement.OrderFullDomain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Tracing out the last output in the uncompressed circuit
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



open QuantumLearning.CombFactor

/-- `front` is given by `U (b,p) i.1 * v i.2`. -/
def front (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ) (i : DoublePin) (b : Bit)
    (p : PairIx) : ℂ := U (b,p) i.1 * v i.2

/-- `whole` is given by `Matrix.of fun r i => if r.1 = low i.1 then front v U (pairBits
i.1,pairBits i.2) (low i.2) r.2 else 0`. -/
def whole (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ) : Matrix Lab Triple ℂ :=
  Matrix.of fun r i => if r.1 = low i.1 then
    front v U (pairBits i.1,pairBits i.2) (low i.2) r.2 else 0

theorem whole_append (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ)
    (r : Lab) (i : DoublePin) (a b : Bit) :
    whole v U r (appendPorts i a b) =
      if r.1 = a then front v U i b r.2 else 0 := by
  simp only [whole,Matrix.of_apply,appendPorts,(unpack _ _).1,(unpack _ _).2]

theorem whole_diagonal (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ) :
    whole v U * copyBasis Ix = lastRows v U := by
  ext r i
  rw [Matrix.mul_apply]
  obtain ⟨a,t⟩ := r
  by_cases h : a = low i <;> simp [h,copyBasis, mul_ite,whole,lastRows,routed,splitRows,
    front,mul_diagonal]

/-- `beforeTrace` is given by `∑ p, conj (front v U i b p) * front v U j d p`. -/
def beforeTrace (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ)
    (i j : DoublePin) (b d : Bit) :=
  ∑ p, conj (front v U i b p) * front v U j d p

theorem whole_gram (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ) (i j : DoublePin)
    (a b c d : Bit) :
    ((whole v U)ᴴ * whole v U) (appendPorts i a b) (appendPorts j c d) =
      if a = c then beforeTrace v U i j b d else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [conjTranspose_apply, whole_append, Complex.star_def]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = c
    · simp [h,beforeTrace]
    · simp [h]
  · intro k _ hk
    simp [hk]
  · simp

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
