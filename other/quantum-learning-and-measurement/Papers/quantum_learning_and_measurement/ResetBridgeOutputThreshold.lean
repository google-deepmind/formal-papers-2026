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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputCut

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

open EchoMemory.Probes

/-- `Spec` is given by `∃ (ω : Type) (_ : Fintype ω) (R : Paths n a b ω m), Layout n b cap R ∧
Local f T D (repeatOutput R)`. -/
def Spec (cap : ℕ → ℕ) (m : ℕ) (f : (Fin p → ℝ) → Mat n)
    (T : Operation a b) (D : Fin p → Operation a b) :=
  ∃ (ω : Type) (_ : Fintype ω) (R : Paths n a b ω m),
    Layout n b cap R ∧ Local f T D (repeatOutput R)

omit [DecidableEq b] in
theorem Spec.sequential {T : Operation a b} (h : Spec cap m f T D)
    (hb : Bounded budget m cap) : Sequential budget m f T D := by
  obtain ⟨ω,_,R,hl,he⟩ := h
  exact ⟨ω,inferInstance,R,hl.runs hb,he⟩

omit [DecidableEq b] in
theorem Sequential.layout [Nonempty a] {T : Operation a b} (h : Sequential budget m f T D)
    (hb : Enough budget m cap) : Spec cap m f T D := by
  obtain ⟨ω,_,R,hr,he⟩ := h
  exact ⟨ω,inferInstance,R,prescribed hr hb,he⟩

/-- `Covers` is given by `∀ (b : Type) [Fintype b] [DecidableEq b] (f : (Fin p → ℝ) → Mat n) (A :
Axis p → Mat n) (T : Operation a b) (D : Fin p → Operation a b), Sensor f A → CPTP T → Joint m f T
D → Spec cap m f T D`. -/
def Covers (a n : Type) [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (p m : ℕ) (cap : ℕ → ℕ) : Prop :=
  ∀ (b : Type) [Fintype b] [DecidableEq b] (f : (Fin p → ℝ) → Mat n) (A : Axis p → Mat n)
    (T : Operation a b) (D : Fin p → Operation a b), Sensor f A → CPTP T →
    Joint m f T D → Spec cap m f T D

theorem each_level (a n : Type) [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype n] [DecidableEq n] [Nonempty n] (p : ℕ) (hm : 2 ≤ m) :
    Covers a n p m cap ↔ Enough (levels a n p) m cap := by
  constructor
  · intro hc
    obtain ⟨_,_,_,hf,ht,hj,hw⟩ := obstruction a n p hm
    obtain ⟨ω,_,R,hr,hl⟩ := hc _ _ _ _ _ hf ht hj
    exact hr.required (hw ω R _ (hr.runs (bounded _ _)) hl).1
  intro hc _ _ _ _ _ _ _ hf ht hj
  exact ((universal_levels hf (by omega) ht).mp hj).layout hc

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
