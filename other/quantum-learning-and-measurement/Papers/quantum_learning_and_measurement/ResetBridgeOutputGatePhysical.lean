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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputGeneral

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

omit [Fintype n] [DecidableEq n] in
theorem matches_local (hg : Sensor g B) (R : Paths n a a ω m) :
    Matches R f g ↔ Local f (gateOp (g 0)) (gateDelta B) (repeatOutput R) := by
  let F := fun V => Radius.Slot.applyK (R (fun _ => V))
  have he : repeatOutput R = picture ∘ F := funext fun _ => (picture_apply _).symm
  rw [he,local_iff,Matches]
  apply and_congr
  · rw [LinearMap.ext_iff]
    exact forall_congr' fun X => by rw [gate_eval]; rfl
  exact forall_congr' fun i => forall_congr' fun X => by rw [gate_diff hg]; rfl

omit [Fintype n] [DecidableEq n] in
theorem normalized_gate (hg : Sensor g (tangent G))
    (he : ∀ i, (G i).IsHermitian) :
    gateOp (g 0) = LinearMap.id ∧ gateDelta (tangent G) = shifts G := by
  have hn : g 0 = 1 := hg.nominal
  constructor
  · refine LinearMap.ext fun X => ?_
    rw [gate_eval,hn,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    rfl
  funext i
  refine LinearMap.ext fun X => ?_
  rw [← gate_diff hg]
  exact (Queries.gate_partial hn he hg.diff i X).deriv

theorem gate_physical [Nonempty a] (hg : Sensor g B) :
    Gate cap m f g ↔ Physical cap m f (gateOp (g 0)) (gateDelta B) := by
  rw [physical_iff]
  simp only [Gate,Spec,matches_local hg]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
