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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputMixedMachine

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
variable {τ : Mat (b × h)} {L : Matrix (n × r) a ℂ}
  {J : Matrix ((b × h) × Fin m) (n × r) ℂ}

theorem mixed_uniform (hm : 0 < m) (ht : ChannelTest K) (hu : Uᴴ * U = 1) :
    ∃ (z : ℕ) (L : Matrix (n × Fin z) a ℂ)
        (J : Matrix ((b × h) × Fin m) (n × Fin z) ℂ),
      z ≤ Fintype.card n * Fintype.card a ∧
      ∃ hd : Dilation K U L J, ∀ (τ : Mat (b × h)) (hτ : τ.PosSemidef ∧ τ.trace = 1),
      let S := machine hd hm ht hu hτ
      Radius.Matches U (S.install m U) (Radius.output K) ∧
      ∀ (k : ℕ) (δ : ℝ) (V : Mat n), Vᴴ * V = 1 → ‖V - U‖ ≤ δ →
        distance (many k (S.install m U V)) (many k (Radius.output K V)) ≤
          3/2 * channelScale m k δ ∧
        ∀ (d e : Type) [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
          (X : Mat d) (P Q : Mat e),
          Adaptive (S.install m U V) (Radius.output K V) k X X P Q →
          traceNorm (P-Q) / 2 ≤ (3/2 * channelScale m k δ) * traceNorm X := by
  obtain ⟨z,L,J,hz,_,hd⟩ := average_dilation hm ht hu
  refine ⟨z,L,J,hz,hd,fun τ hτ => ?_⟩
  have hs := machine_approximates hd hm ht hu hτ
  refine ⟨hs.matches hu,fun k δ V hv hb => ⟨hs.parallel hm ht hu hv hb k,?_⟩⟩
  intro d e _ _ _ _ X P Q hw
  have hc := (machine hd hm ht hu hτ).install_valid m hu hv
  exact (hw.bound hc (output_valid hm ht hv) (localCost_nonneg _ _) (hs V hv)).trans
    (mul_le_mul_of_nonneg_right (cost_scale m k (norm_nonneg _) hb) (norm_nonneg' _))

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
