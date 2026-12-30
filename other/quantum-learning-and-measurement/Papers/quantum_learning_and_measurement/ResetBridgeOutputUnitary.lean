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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputLeast
public import Papers.quantum_learning_and_measurement.StopBridgeNominal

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

variable {H : Fin p → Mat n} {G : Fin p → Mat a}

theorem unitary_joint [Nonempty a] (hf : Sensor f (tangent H)) (hm : 0 < m)
    (hh : ∀ i, (H i).IsHermitian) (hg : ∀ i, (G i).IsHermitian) :
    Joint m f LinearMap.id (shifts G) ↔ Transforms m H G :=
  (joint_iff _).trans (unitary_iff hf hm hh hg)

theorem unitary_design [Nonempty a] (hf : Sensor f (tangent H)) (hm : 0 < m)
    (hh : ∀ i, (H i).IsHermitian) (hg : ∀ i, (G i).IsHermitian)
    (hb : Fintype.card a ≤ budget) :
    Sequential budget m f LinearMap.id (shifts G) ↔ Transforms m H G := by
  refine ⟨fun h => (unitary_joint hf hm hh hg).mp h.joint,?_⟩
  intro ht
  obtain ⟨Φ,_,hl⟩ := ht.implementation hf hm hh hg
  rw [← fixed_cross]
  exact no_feedback hf hm hl hb

theorem identity_lower [Nonempty a] (hf : f 0 = 1) {D : Fin p → Operation a a}
    (hs : Sequential budget m f LinearMap.id D) (hm : 2 ≤ m) :
    Fintype.card a ≤ budget := by
  obtain ⟨ω,_,R,hr,hl⟩ := hs
  have hh := hl.1
  rw [hf,repeatOutput,← picture_apply] at hh
  have he := picture_injective hh
  exact identity_register hr ⟨0,by omega⟩ hm (fun X => LinearMap.congr_fun he X)

theorem unitary_least [Nonempty a] (hf : Sensor f (tangent H)) (hm : 2 ≤ m)
    (hh : ∀ i, (H i).IsHermitian) (hg : ∀ i, (G i).IsHermitian)
    (ht : Joint m f LinearMap.id (shifts G)) :
    IsLeast {k | Sequential k m f LinearMap.id (shifts G)} (Fintype.card a) := by
  have hp : 0 < m := by omega
  exact ⟨(unitary_design hf hp hh hg le_rfl).mpr ((unitary_joint hf hp hh hg).mp ht),
    fun _ hb => identity_lower hf.nominal hb hm⟩

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
