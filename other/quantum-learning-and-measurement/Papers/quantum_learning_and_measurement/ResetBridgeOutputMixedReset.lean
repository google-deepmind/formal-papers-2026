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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputMixed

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

/-- `mixedDecoder` in the companion construction. -/
def mixedDecoder (G : Matrix b a ℂ) (τ : Mat b) : Option (b × a) → Matrix b a ℂ
  | none => G
  | some i => returner (CFC.sqrt τ) (CFC.sqrt (1 - Gᴴ * G)) i

open scoped Classical in
theorem sqrt_gram {a : Type} [Fintype a] {X : Mat a} (hx : X.PosSemidef) :
    (CFC.sqrt X)ᴴ * CFC.sqrt X = X ∧ CFC.sqrt X * (CFC.sqrt X)ᴴ = X := by
  classical
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self _ hx.nonneg]
  exact ⟨rfl,rfl⟩

theorem mixedDecoder_gram {G : Matrix b a ℂ} {τ : Mat b} (hg : (1 - Gᴴ * G).PosSemidef)
    (ht : τ.PosSemidef ∧ τ.trace = 1) : ∑ i, (mixedDecoder G τ i)ᴴ * mixedDecoder G τ i = 1 := by
  simp only [Fintype.sum_option,mixedDecoder,mixed_gram,(sqrt_gram ht.1).2,
    ht.2, one_smul, (sqrt_gram hg).1]
  abel

theorem mixedDecoder_map {G : Matrix b a ℂ} {τ : Mat b} (hg : (1 - Gᴴ * G).PosSemidef)
    (ht : τ.PosSemidef ∧ τ.trace = 1) (X : Mat a) :
    channelMap (mixedDecoder G τ) X = G * X * Gᴴ + ((1 - Gᴴ * G) * X).trace • τ := by
  rw [channelMap,Fintype.sum_option]
  change G * X * Gᴴ + channelMap (returner (CFC.sqrt τ) (CFC.sqrt (1 - Gᴴ * G))) X = _
  rw [mixed_map,(sqrt_gram ht.1).2,(sqrt_gram hg).1]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
