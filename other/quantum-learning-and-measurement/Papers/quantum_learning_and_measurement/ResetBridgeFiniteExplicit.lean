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

public import Papers.quantum_learning_and_measurement.ResetBridgeFinitePlan

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.CombFactor QuantumLearning.Block.Last CalibrationDecisions

variable {p : List Port} {a : Port} {T U A B Ω : Type}
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Ω]
  {pre : Earlier T} {L : Mat T} {X Y H K : Mat (B × T × A)}
  {m k n N R : ℕ} {ε η : ℝ}
variable {e : history p ≃ B × T × A}
open MeasureTheory Block.Learn
variable {I : Type} [MeasurableSpace I] {t : ℕ}
  {Z W : Sq p ℂ}
variable {q : List Port} {H' K' : Sq (a :: p) ℂ}
  {i : a.input} {o : a.output}

omit [DecidableEq B] [Fintype A] in
theorem Trimming.explicit [Finite A] (h : Trimming p q) {e : history q ≃ B × T × A}
    (hc : Corresponds pre e)
    (hr : 0 < R) (he : 0 < ε) (he' : ε ≤ 1) (hη : 0 < η) :
    let d := inputDim q * outputDim q
    let t := min R (d ^ 2)
    let n := Block.Learn.count d R ε η
    (n*t : ℕ) ∈ h.design R ε η ∧
    ((n*t : ℕ) : ℝ) ≤ Block.Learn.constant η * rate q R ε ∧
    ∃ (Ω : Type) (_ : Fintype Ω) (L : Readout (history q) t Ω)
      (Y : (Fin n → Ω) → Sq p ℂ), (∀ w, Physical p (Y w)) ∧
      ∀ Z, Physical p Z → 1 - η ≤ Block.Learn.chance (results L (h.restrict Z))
        (fun w => Forecast p Z (Y w) ε) := by
  classical
  let _ := Fintype.ofFinite A
  rw [rate,← Ports.size q,Fintype.card_congr e]
  intro d t n
  have hd : 0 < d := Fintype.card_pos
  have ht : 0 < t := Block.Learn.length_pos hd hr
  suffices hu : ∃ (Ω : Type) (_ : Fintype Ω) (L : Readout (history q) t Ω)
      (Y : (Fin n → Ω) → Sq p ℂ), (∀ w, Physical p (Y w)) ∧
      ∀ Z, Physical p Z → 1 - η ≤ Block.Learn.chance (results L (h.restrict Z))
        (fun w => Forecast p Z (Y w) ε) from
    ⟨⟨t,n,ht,min_le_left _ _,le_rfl,hu⟩,design_cost hd hr he he' hη,hu⟩
  obtain ⟨Ω,_,L,hy,hs⟩ := explicit_readout pre A B hr he he' hη
  have hw (w : Fin n → Ω) : Physical q (arrange e (L.fit pre w)) :=
    (physical_iff h.coreIn h.coreOut).mpr ((hc _).mp (hy w))
  refine ⟨Ω,inferInstance,reroute e L,_,fun w => h.extend_valid _ (hw w),?_⟩
  intro Z hz
  let X := arrange e.symm (h.restrict Z)
  have hx : pre.Deterministic X := hc.pull (h.restrict_valid _ hz).proc
  have heq : arrange e X = h.restrict Z := reverse e.symm _
  have hw' : (fun w : Fin n → Ω => Forecast p Z (h.extend (arrange e (L.fit pre w))) ε) =
      fun w => pre.dist X (L.fit pre w) / 2 ≤ ε := by
    funext w
    rw [h.pull_iff (hw w) hz,← heq,hc.forecast hx (hw w),reverse,
      div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm ε]
  rw [hw',← heq,reroute_law]
  exact hs X hx

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
