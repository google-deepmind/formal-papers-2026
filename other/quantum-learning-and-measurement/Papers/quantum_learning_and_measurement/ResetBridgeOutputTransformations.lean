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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputActionSensor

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
open Operations.Queries

/-- `queries` is given by `{m | Gate (fun _ => Fintype.card n) m f g}`. -/
def queries (f g : (Fin p → ℝ) → Mat n) : Set ℕ :=
  {m | Gate (fun _ => Fintype.card n) m f g}

theorem queries_iff [Nonempty n] {g : (Fin p → ℝ) → Mat n} {B : Axis p → Mat n}
    (hf : Sensor f A) (hg : Sensor g B) :
    m ∈ queries f g ↔ 0 < m ∧ m ∈ gateCounts f g := by
  change Gate _ _ _ _ ↔ _
  rw [gate_counts_iff hg]
  constructor
  · intro h
    obtain ⟨_,_,_,hr,_⟩ := (show Gate _ _ _ _ from h)
    exact ⟨hr.positive,((gate_physical hg).mp h).joint⟩
  rintro ⟨hm,h⟩
  exact (gate_test hf hg hm).mpr ⟨(gate_joint hf hg hm).mp h,fun _ _ => le_rfl⟩

theorem query_least [Nonempty n] {g : (Fin p → ℝ) → Mat n} {B : Axis p → Mat n}
    (hf : Sensor f A) (hg : Sensor g B) (hm : 0 < m) (h : IsLeast (gateCounts f g) m) :
    IsLeast (queries f g) m :=
  ⟨(queries_iff hf hg).mpr ⟨hm,h.1⟩,fun _ hk => h.2 ((queries_iff hf hg).mp hk).2⟩

theorem transformations [Nonempty n] (hf : Full H) (hs : Sensor f (tangent H))
    (hn : 2 ≤ Fintype.card n) :
    IsLeast (queries f (fun θ => (f θ)ᴴ)) (Fintype.card n ^ 2 - 1) ∧
    IsLeast (queries f (fun θ => (f θ)ᵀ)) (Fintype.card n + 1) ∧
    IsLeast (queries f (fun θ => (f θ).map star)) (Fintype.card n - 1) := by
  obtain ⟨hi,ht,hc⟩ := hf.least hs hn
  have hz : 4 ≤ Fintype.card n ^ 2 := by nlinarith
  exact ⟨query_least hs (adjoint_sensor hs) (by omega) hi,
    query_least hs (transpose_sensor hs) (by omega) ht,
    query_least hs (conjugate_sensor hs) (by omega) hc⟩

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
