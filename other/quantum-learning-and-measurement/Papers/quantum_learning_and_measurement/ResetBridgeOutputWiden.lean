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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputConform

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
variable {W : Type} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {L : Action n a b ι} {P : W → Action n a b ι}
open Reuse.Records

omit [Fintype b] [DecidableEq b] [DecidableEq n] [Fintype n] in
theorem link_carry (L : Action n a d ι) {U : Matrix h d ℂ} (hu : Uᴴ * U = 1)
    (x : d) {Y : Mat (b × d)} {Z : Mat (b × h)}
    (hz : ∀ X, decode Z X = decode Y (channelMap (unpack x U) X)) (V : Mat n) :
    link (carry L U) V Z = link L V Y := by
  rw [link,link]
  refine congrArg picture (LinearMap.ext fun X => ?_)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,Radius.Slot.applyK_eval,
    Radius.Slot.applyK_eval,hz]
  change decode Y (channelMap (unpack x U) (channelMap (fun i => carry L U i V) X)) =
    decode Y (channelMap (fun i => L i V) X)
  rw [carry_map,unpack_inverse hu]

theorem widen [Nonempty d] (L : Action n a d ι) {S : Schedule n d b m}
    (hs : Broad n b cap S) (hd : Fintype.card d ≤ budget) :
    ∃ (P : Action n a (Fin budget) (Branch n a (Fin budget)))
      (T : Schedule n (Fin budget) b m),
      key P = key L ∧ Broad n b cap T ∧ ∀ V Q, link P V (T Q) = link L V (S Q) := by
  obtain ⟨ω,_,R,hr,rfl⟩ := hs.finite
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card d ≤ Fintype.card (Fin budget) by rwa [Fintype.card_fin])
  obtain ⟨U,hu⟩ := pack j
  obtain ⟨x⟩ := (inferInstance : Nonempty d)
  obtain ⟨η,_,B,hb,he⟩ := hr.prepared (unpack_complete hu x)
  have : Nonempty (Fin budget) := ⟨j x⟩
  refine ⟨conform (carry L U),result B,(conform_key _).trans (carry_key L hu),
    hb.broad,fun V Q => ?_⟩
  rw [conform_link]
  exact link_carry L hu x (he Q) V

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
