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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputAdaptiveDiamond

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
variable {F : Operation (Slots m n) (b × a)} {S : Simulator n a b}

omit [Fintype a] [DecidableEq b] in
theorem original_valid (hf : Slot.Experiment F) (hv : Vᴴ * V = 1) :
    Valid (Slot.original F V) :=
  hf.normalized (fun _ => choiOp V) (fun _ => unitary_channel V hv)

theorem experiment_design [Nonempty b] (hf : Slot.Experiment F)
    (hm : 0 < m) (hu : Uᴴ * U = 1) :
    ∃ S : Simulator n a b, Approximates m U S (Slot.original F) := by
  obtain ⟨P,rfl⟩ := Slot.kraus hf.complete.positive
  let Q := fun i => Option.elim i 0 P
  have ht : ChannelTest (Slot.memory Q) :=
    (Slot.test_iff Q).mpr (by rw [show Slot.applyK Q = _ from Slot.pad P]; exact hf)
  have he : Radius.output (Slot.memory Q) = Slot.original (Slot.applyK P) := by
    rw [funext (Slot.memory_output Q),show Slot.applyK Q = _ from Slot.pad P]
  rw [← he]
  exact channel_design hm ht hu

theorem adaptive_radius [Nonempty b] (hf : Slot.Experiment F)
    (hm : 0 < m) (hu : Uᴴ * U = 1) :
    ∃ S : Simulator n a b, Radius.Matches U (S.install m U) (Slot.original F) ∧
      ∀ (k : ℕ) (δ : ℝ) (V : Mat n), Vᴴ * V = 1 → ‖V - U‖ ≤ δ →
        distance (many k (S.install m U V)) (many k (Slot.original F V)) ≤
          3/2 * channelScale m k δ ∧
        ∀ (d h : Type) [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h]
          (X : Mat d) (P Q : Mat h),
          Adaptive (S.install m U V) (Slot.original F V) k X X P Q →
          traceNorm (P-Q) / 2 ≤ (3/2 * channelScale m k δ) * traceNorm X := by
  obtain ⟨S,hs⟩ := experiment_design hf hm hu
  refine ⟨S,hs.matches hu,fun k δ V hv hb => ?_⟩
  have hc := S.install_valid m hu hv
  have ht := original_valid hf hv
  have hz := cost_scale m k (norm_nonneg _) hb
  refine ⟨((hs V hv).parallel_bound hc ht (localCost_nonneg _ _) k).trans hz,?_⟩
  intro d h _ _ _ _ X P Q hw
  exact (hw.bound hc ht (localCost_nonneg _ _) (hs V hv)).trans
    (mul_le_mul_of_nonneg_right hz (norm_nonneg' _))

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
