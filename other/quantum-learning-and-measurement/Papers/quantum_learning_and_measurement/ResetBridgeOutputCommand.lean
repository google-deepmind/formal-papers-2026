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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputQuery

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

/-- `PerformsMap` is given by `∃ (ω : Type) (_ : Fintype ω) (R : Paths n a b ω m), Runs n b budget
R ∧ ∀ V X, channelMap (R (fun _ => V)) X = F V X`. -/
def PerformsMap (budget m : ℕ) (F : Mat n → Mat a → Mat b) :=
  ∃ (ω : Type) (_ : Fintype ω) (R : Paths n a b ω m),
    Runs n b budget R ∧ ∀ V X, channelMap (R (fun _ => V)) X = F V X

omit [DecidableEq b] in
theorem finish (budget : ℕ) {L : Action n a b ι} (hl : Stage L) :
    PerformsMap budget 1 (fun V => channelMap (fun i => L i V)) :=
  ⟨ι,inferInstance,last L,.finish hl,fun _ _ => rfl⟩

omit [DecidableEq b] in
theorem PerformsMap.before {F : Mat n → Mat d → Mat b} (hf : PerformsMap budget m F)
    (hd : Fintype.card d ≤ budget) {L : Action n a d ι} (hl : Stage L) :
    PerformsMap budget (m+1) (fun V X => F V (channelMap (fun i => L i V) X)) := by
  obtain ⟨ω,_,R,hr,he⟩ := hf
  let R' : ∀ _ : ι, Paths n d b ω m := fun _ => R
  refine ⟨Σ _ : ι, ω,inferInstance,prepend L R',.step hd hl (fun _ => hr),?_⟩
  intro V X
  dsimp only
  rw [← he,channelMap,Fintype.sum_sigma]
  simpa only [R',prepend,Radius.compose,channelMap,Fintype.sum_prod_type] using
    Radius.map_compose (R (fun _ => V)) (fun i => L i V) X

omit [DecidableEq h] [DecidableEq e] in
omit [DecidableEq b] in
theorem PerformsMap.sequential {F : Mat n → Mat a → Mat b} (hf : PerformsMap budget m F)
    (hk : Performs K f N D) (he : ∀ V X, returned K V X = F V X) :
    Sequential budget m f (Operations.cross N N) D := by
  classical
  obtain ⟨ω,_,R,hr,hr'⟩ := hf
  have ht : repeatOutput R = Radius.output K := by
    funext V
    rw [repeatOutput,← picture_apply,← picture_returned]
    exact congrArg picture (LinearMap.ext fun X => (hr' V X).trans (he V X).symm)
  refine ⟨ω,inferInstance,R,hr,?_⟩
  rw [ht,test_local]
  exact ⟨hk.nominal,hk.changes⟩

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
