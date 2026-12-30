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

public import Papers.quantum_learning_and_measurement.ParityGateColumns

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A signed observable as a trace-preserving instrument with two reported outcomes
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

/-- `proj` is given by `(1/2:ℂ) • (1 + (bitSign g:ℂ) • S)`. -/
def proj (S : Mat Joint) (g : Bool) : Mat Joint :=
  (1/2:ℂ) • (1 + (bitSign g:ℂ) • S)

/-- `rowK` is given by `Matrix.of fun _ i => proj S r.1 r.2 i`. -/
def rowK (S : Mat Joint) (r : Read) : Matrix Unit Joint ℂ :=
  Matrix.of fun _ i => proj S r.1 r.2 i

lemma proj_square {S : Mat Joint} (hs : Sᴴ = S) (hu : Sᴴ * S = 1) (g : Bool) :
    (proj S g)ᴴ * proj S g = proj S g := by
  rw [hs] at hu
  cases g <;> norm_num [proj,bitSign,Matrix.conjTranspose_smul,hs,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_add,Matrix.add_mul,hu] <;> module

lemma rows_preserve {S : Mat Joint} (hs : Sᴴ = S) (hu : Sᴴ * S = 1) (g : Bool) :
    (∑ j, (rowK S (g,j))ᴴ * rowK S (g,j)) = proj S g := by
  refine Eq.trans ?_ (proj_square hs hu g)
  ext i j
  simp [Matrix.mul_apply,Matrix.sum_apply,rowK]

lemma rows_complete {S : Mat Joint} (hs : Sᴴ = S) (hu : Sᴴ * S = 1) :
    ∑ r, (rowK S r)ᴴ * rowK S r = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [rows_preserve hs hu]
  norm_num [proj,bitSign]
  module

lemma mark_expect (K : Matrix Unit Joint ℂ) (x : Col Joint) :
    mark K x = (xᴴ * (Kᴴ * K) * x) () () := by
  rw [← Matrix.mul_assoc xᴴ,Matrix.mul_assoc,← Matrix.conjTranspose_mul,mark]
  simp [Matrix.mul_apply,mul_comm]

lemma rows_eval {S : Mat Joint} (hs : Sᴴ = S) (hu : Sᴴ * S = 1) (g : Bool)
    (x : Col Joint) :
    ∑ j, mark (rowK S (g,j)) x = (xᴴ * proj S g * x) () () := by
  rw [← rows_preserve hs hu g,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply]
  simp only [mark_expect]

theorem rows_mean {S : Mat Joint} (hs : Sᴴ = S) (hu : Sᴴ * S = 1) (x : Col Joint) :
    response (rowK S) x = (xᴴ * S * x) () () := by
  rw [response,Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,rows_eval hs hu]
  have hd : proj S false - proj S true = S := by
    norm_num [proj,bitSign]
    module
  conv_rhs => rw [← hd,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply]
  norm_num [bitSign]
  ring
end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
