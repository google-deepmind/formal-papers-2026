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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputDistance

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
open Testing Testing.Diamond

variable [Nonempty b] [Nonempty a]

theorem distance_pure (hc : Valid C) (ht : Valid T) :
    ∃ x : a × a → ℂ, (vecMulVec x (star x)).trace = 1 ∧
      traceNorm (applyWith C (vecMulVec x (star x)) -
        applyWith T (vecMulVec x (star x))) / 2 = distance C T := by
  have hx := scaled_proc hc
  have hy := scaled_proc ht
  obtain ⟨x,hz,he⟩ := pure_attains (hx.1.isHermitian.sub hy.1.isHermitian)
  rw [channel_sub,scaled_amplify,scaled_amplify] at he
  exact ⟨x,hz,by rw [he,distance_eq hc ht,(single_identity (proper b a) hy hx).1]⟩

theorem distance_uniform (hc : Valid C) (ht : Valid T) :
    Uniform C T (distance C T) := by
  intro r _ _ X
  have hx := scaled_proc hc
  have hy := scaled_proc ht
  rw [distance_eq hc ht,(single_identity (proper b a) hy hx).1,← scaled_amplify,
    ← scaled_amplify,← channel_sub,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (induced _ X) (by norm_num)

theorem distance_refs (hc : Valid C) (ht : Valid T) :
    IsGreatest {z : ℝ | ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d)
        (X : Mat (a × d)), traceNorm X ≤ 1 ∧
        traceNorm (applyWith C X - applyWith T X) / 2 = z}
      (distance C T) := by
  constructor
  · obtain ⟨x,hz,he⟩ := distance_pure hc ht
    exact ⟨a,inferInstance,inferInstance,_,(pure_norm x hz).le,he⟩
  rintro _ ⟨d,_,_,X,hx,rfl⟩
  exact (distance_uniform hc ht d X).trans (mul_le_of_le_one_right (distance_nonneg C T) hx)

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
