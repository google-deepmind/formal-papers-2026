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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorJointRecords

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
open QuantumLearning.Block QuantumLearning.Block.Lower QuantumLearning.Block.Last
variable {B A T P κ Ω : Type}
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {ε γ N : ℝ} {n r : ℕ} {pre : Earlier T}
open QuantumLearning.CombFactor QuantumLearning.Reset.FinitePorts
variable {p q' : List Port} {e : history p ≃ B × T × A} {η : ℝ}

theorem lower (h : Corresponds pre e)
    (hb : 2 ≤ Fintype.card B) (hr : 0 < r)
    (he : 0 < ε) (he' : 48 * gain * ε < 1) (hη : η < 1 / 2)
    (hn : n ∈ permitted pre e r ε η) :
    rate p r ε ≤ 12 * factor (1/2 - η) * n := by
  obtain ⟨m,hm,I,_,Y,hy,hv,u,hu,hs⟩ := hn
  have ht := (arrange_continuous e.symm).measurable.comp hy
  have hγ : 0 < 1/2 - η := sub_pos.mpr hη
  have hl := interaction hu hb hr he he' hγ ht
  have hgood (X : Source B (T × A)) : 1/2 + (1/2-η) ≤
      (hu.simulate.law X).real {y | pre.dist X.val ((arrange e.symm ∘ Y) y) / 2 ≤ ε} := by
    have heq : {y | pre.dist X.val ((arrange e.symm ∘ Y) y) / 2 ≤ ε} =
        {y | Forecast p (arrange e X.val) (Y y) ε} := by
      ext y
      simp only [Set.mem_ofPred_eq, Function.comp_apply,h.forecast (pre.of_device X.property) (hv
          y)]
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm ε]
    rw [heq]
    exact (by linarith : 1/2 + (1/2-η) ≤ 1 - η).trans (hs X)
  specialize hl hgood
  dsimp only at hl
  rw [rate,← Ports.size p,Fintype.card_congr e,Block.Learn.target]
  have hp := factor_pos hγ
  rw [div_le_iff₀ (by positivity)]
  exact ((div_le_iff₀ (by positivity)).mp (hl.trans (Nat.cast_le.mpr hm))).trans_eq (by ring)

/-- `Sharp` is given by `sInf S ∈ S ∧ rate p r ε ≤ 12 * factor (1/2 - η) * sInf S ∧ ((sInf S : ℕ)
: ℝ) ≤ Block.Learn.constant η * rate p r ε`. -/
def Sharp (S : Set ℕ) (p : List Port) (r : ℕ) (ε η : ℝ) : Prop :=
  sInf S ∈ S ∧ rate p r ε ≤ 12 * factor (1/2 - η) * sInf S ∧
    ((sInf S : ℕ) : ℝ) ≤ Block.Learn.constant η * rate p r ε

theorem minimax (h : Corresponds pre e)
    (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (hb : 2 ≤ Fintype.card B) (hr : 0 < r)
    (he : 0 < ε) (he' : 48 * gain * ε < 1)
    (hη : 0 < η) (hη' : η < 1 / 2)
    {S : Set ℕ} (hu : fixed p r ε η ⊆ S) (hl : S ⊆ permitted pre e r ε η) :
    Sharp S p r ε η := by
  have h₁ : ε ≤ 1 := by unfold gain at he'; linarith
  obtain ⟨N,hN,hc⟩ := h.upper hi ho hr he h₁ hη
  have hm := Nat.sInf_mem (show S.Nonempty from ⟨_,hu hN⟩)
  refine ⟨hm,lower h hb hr he he' hη' (hl hm),?_⟩
  rw [rate,← Ports.size p]
  exact (Nat.cast_le.mpr (Nat.sInf_le (hu hN))).trans hc

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
