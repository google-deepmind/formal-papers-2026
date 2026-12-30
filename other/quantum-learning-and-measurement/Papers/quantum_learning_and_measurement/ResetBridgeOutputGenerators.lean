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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputRawStage
public import Papers.quantum_learning_and_measurement.StopBridgeTransformGates

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
    _root_.Papers.quantum_learning_and_measurement.Phase.Operations
  _root_.Papers.quantum_learning_and_measurement.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
variable {g : (Fin p → ℝ) → Mat a} {B : Axis p → Mat a}
  {H : Fin p → Mat n} {G : Fin p → Mat a} {U : Mat n} {V : Mat a}

/-- `center` is given by `fun θ => f θ * (f 0)ᴴ`. -/
def center (f : (Fin p → ℝ) → Mat n) : (Fin p → ℝ) → Mat n :=
  fun θ => f θ * (f 0)ᴴ

/-- `generator` is given by `(-Complex.I) • (A (some i) * (A none)ᴴ)`. -/
def generator (A : Axis p → Mat n) (i : Fin p) : Mat n :=
  (-Complex.I) • (A (some i) * (A none)ᴴ)

theorem generator_tangent (A : Axis p → Mat n) (i : Fin p) :
    tangent (generator A) (some i) = A (some i) * (A none)ᴴ := by
  change Complex.I • (-Complex.I) • _ = _
  rw [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

theorem reverse_unit {U : Mat n} (hu : Uᴴ * U = 1) : U * Uᴴ = 1 :=
  mul_eq_one_comm.mp hu

theorem center_sensor (hf : Sensor f A) : Sensor (center f) (tangent (generator A)) := by
  refine ⟨reverse_unit (hf.unitary 0),fun θ => ?_,fun i => ?_⟩
  · rw [center,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc (f θ)ᴴ,hf.unitary,Matrix.one_mul,reverse_unit (hf.unitary _)]
  rw [generator_tangent,← hf.nominal]
  have he := matrix_product (hf.diff i) (hasDerivAt_const (0:ℝ) (f 0)ᴴ)
  rw [Matrix.mul_zero,add_zero] at he
  exact he

theorem generator_hermitian (hf : Sensor f A) (i : Fin p) :
    (generator A i).IsHermitian := by
  have hd := matrix_product (hf.diff i) (dagger_diff (hf.diff i))
  simp only [reverse_unit (hf.unitary _),Pi.single_zero,hf.nominal] at hd
  have he := hd.unique (hasDerivAt_const (0:ℝ) (1:Mat n))
  have hz := eq_neg_of_add_eq_zero_right he
  rw [IsHermitian,generator,conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,
    Complex.star_def,map_neg,Complex.conj_I,neg_neg,hz,smul_neg,neg_smul]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
