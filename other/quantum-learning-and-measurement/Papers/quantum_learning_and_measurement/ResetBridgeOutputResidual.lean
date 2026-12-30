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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputTaylor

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
open _root_.Papers.quantum_learning_and_measurement.Phase.Radius QuantumLearning.Block.Lower
variable {C T : Mat (b × a)} {U V : Mat n} {k j : ℕ} {δ ε : ℝ}
open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
variable {W : Matrix b (Slots m n × a) ℂ}
  {L : Matrix (n × r) a ℂ} {J : Matrix (b × Fin m) (n × r) ℂ}

/-- `residual` is given by `CFC.sqrt (1 - Gᴴ * G)`. -/
def residual (G : Matrix b a ℂ) := CFC.sqrt (1 - Gᴴ * G)

omit [DecidableEq b] in
theorem residual_sum {G : Matrix b a ℂ} (hg : (1 - Gᴴ * G).PosSemidef) :
    Gᴴ * G + (residual G)ᴴ * residual G = 1 := by
  rw [residual,(sqrt_gram hg).1,add_sub_cancel]

omit [DecidableEq b] in
theorem residual_valid {G : Matrix b a ℂ} (hg : (1 - Gᴴ * G).PosSemidef) :
    (1 - (residual G)ᴴ * residual G).PosSemidef := by
  rw [← residual_sum hg,add_sub_cancel_right]
  exact posSemidef_conjTranspose_mul_self _

theorem residual_zero (hd : Dilation W U L J) (hm : 0 < m) :
    feed L (residual (selection J)) U = 0 := by
  rw [feed_apply]
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (residual (selection J))ᴴ,
    residual,(sqrt_gram (hd.defect hm).1).1,(hd.defect hm).2,Matrix.mul_zero]

theorem residual_bound (hd : Dilation W U L J) (hm : 0 < m) (ht : ChannelTest W)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ‖residual (selection J) * prepared L (pureGate m U V)‖ ≤ (m:ℝ) * ‖V-U‖ := by
  have he := (feed_bound (hd.encoder hm ht hu) (residual_valid (hd.defect hm).1) _).trans
    (echo_power_distance hm hu hv)
  rw [map_sub,residual_zero hd hm,sub_zero] at he
  exact he

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
