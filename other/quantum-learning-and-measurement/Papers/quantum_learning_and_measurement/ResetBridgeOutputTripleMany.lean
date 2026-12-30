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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputTripleSingle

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
open NormedSpace
variable {X Y : Mat Qubit} {u t v : ℝ} {z : ℂ}
open _root_.Papers.quantum_learning_and_measurement.Phase.Certification
variable {P Q : Mat (Qubit × Qubit)}

theorem rescale_gap {c d r : ℝ} (hc : 1 ≤ c) (hd : min 1 r / 1944 ≤ d) :
    min 1 (c*r) / 19440 ≤ min 1 (c*d) / 10 := by
  have h : min 1 (c*r) ≤ c * min 1 r := by
    rw [mul_min_of_nonneg _ _ (by linarith only [hc] : 0 ≤ c),mul_one]
    exact le_min ((min_le_left _ _).trans hc) (min_le_right _ _)
  have hh := mul_le_mul_of_nonneg_left hd (by linarith only [hc] : 0 ≤ c)
  rw [div_le_div_iff₀ (by norm_num) (by norm_num),min_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤
      19440)]
  exact le_min (by linarith only [min_le_left (1:ℝ) (c*r)]) (by linarith only [h,hh])

theorem triple_state_many (hm : 2 ≤ m) (hd : 0 ≤ δ) (S : Simulator Qubit Unit Qubit) :
    ∃ t, triple m δ t ∧
      let V := turn echoPauliZ t
      Around 1 δ V ∧ ∀ k : ℕ, 0 < k →
      stateScale m k δ / 19440 ≤ traceNorm
        (copies k (source (S.install m 1 V)) - copies k (echoPlusOut (echoTwo m V))) / 2 := by
  obtain ⟨t,ht,he⟩ := triple_state hm hd S
  have hv := triple_ball hm hd ht
  refine ⟨t,ht,hv,fun k hk => ?_⟩
  have hs := (S.install_valid m (U := 1) (by simp) hv.1).state
  exact (rescale_gap (Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ k from hk) :
    (1:ℝ) ≤ (k:ℝ))) he).trans (collective_distance hs.1 (echoPlusOut_psd _)
      hs.2 (echoPlusOut_trace (echoTwo_unitary m hv.1)) hk)

theorem triple_channel_many (hm : 2 ≤ m) (hd : 0 ≤ δ) (S : Simulator Qubit Qubit Qubit) :
    ∃ t, triple m δ t ∧
      let V := turn echoPauliZ t
      Around 1 δ V ∧ ∀ k : ℕ, 0 < k →
      channelScale m k δ / 19440 ≤ distance
        (many k (S.install m 1 V)) (many k (choiOp (echoTwo m V))) := by
  obtain ⟨t,ht,he⟩ := triple_channel hm hd S
  have hv := triple_ball hm hd ht
  refine ⟨t,ht,hv,fun k hk => ?_⟩
  have hs := (S.install_valid m (U := 1) (by simp) hv.1).channel
  exact (rescale_gap (by exact_mod_cast (show 1 ≤ k from hk) : (1:ℝ) ≤ (k:ℝ)) he).trans
    (channel_amplification hs (echoTwo_unitary m hv.1) k)

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
