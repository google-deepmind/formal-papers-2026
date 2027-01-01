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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputLocal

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

/-- `Joint` is given by `∃ F : Operation (Slots m n) (b × a), Radius.Slot.Experiment F ∧ Local f R
D (Radius.Slot.original F)`. -/
def Joint (m : ℕ) (f : (Fin p → ℝ) → Mat n) (R : Operation a b) (D : Fin p → Operation a b) :=
  ∃ F : Operation (Slots m n) (b × a),
    Radius.Slot.Experiment F ∧ Local f R D (Radius.Slot.original F)

/-- `unfoldTest` is given by `Matrix.of fun z u => K (z.1,i) (u,z.2)`. -/
def unfoldTest (K : Matrix (b × h) (Slots m n × a) ℂ) (i : h) :
    Matrix (b × a) (Slots m n) ℂ :=
  Matrix.of fun z u => K (z.1,i) (u,z.2)

omit [Fintype n] [Fintype a] [Fintype b] [Fintype h]
  [DecidableEq n] [DecidableEq a] [DecidableEq b] [DecidableEq h] in
theorem foldTest (K : Matrix (b × h) (Slots m n × a) ℂ) :
    Radius.Slot.memory (unfoldTest K) = K := rfl

omit [DecidableEq h] in
omit [DecidableEq b] in
theorem slot_of_test (hk : ChannelTest K) :
    Radius.Slot.Experiment (Radius.Slot.applyK (unfoldTest K)) ∧
    Radius.Slot.original (Radius.Slot.applyK (unfoldTest K)) = Radius.output K := by
  classical
  exact ⟨(Radius.Slot.test_iff (unfoldTest K)).mp hk,funext fun V =>
    (Radius.Slot.memory_output (unfoldTest K) V).symm⟩

omit [DecidableEq b] in
theorem joint_iff (R : Operation a b) :
    Joint m f R D ↔ Requests m f R D := by
  classical
  constructor
  · rintro ⟨F,hf,hl⟩
    obtain ⟨ι,_,K,hk,he⟩ := hf.as_test
    rw [← he,test_local] at hl
    exact ⟨ι,inferInstance,K,hk,hl⟩
  rintro ⟨ι,_,K,hk,ht⟩
  obtain ⟨hs,he⟩ := slot_of_test hk
  exact ⟨_,hs,he.symm ▸ (test_local R).mpr ht⟩

theorem feasibility [Nonempty a] (hf : Sensor f A) (hm : 0 < m)
    {R : Operation a b} (hc : CPTP R) (D : Fin p → Operation a b) :
    ∃ N : Matrix (b × Fin (choi R).rank) a ℂ, Nᴴ*N = 1 ∧ Minimal N ∧
      R = Operations.cross N N ∧ (Joint m f R D ↔ Operations.Admissible m A N D) := by
  obtain ⟨N,hn,hmin,hr,he⟩ := requests_iff hf hm hc D
  exact ⟨N,hn,hmin,hr,(joint_iff _).trans he⟩

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
