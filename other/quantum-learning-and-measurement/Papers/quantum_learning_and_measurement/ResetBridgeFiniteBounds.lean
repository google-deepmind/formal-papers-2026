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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteBudgets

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

omit [DecidableEq B] [Fintype A] in
theorem Corresponds.upper [Finite A] (h : Corresponds pre e)
    (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (hr : 0 < R) (he : 0 < ε) (he' : ε ≤ 1) (hη : 0 < η) :
    ∃ N ∈ fixed p R ε η, (N : ℝ) ≤
      Block.Learn.constant η * Block.Learn.target (Fintype.card (history p)) R ε := by
  classical
  let _ := Fintype.ofFinite A
  obtain ⟨t,n,hp,ht,_,hc,Ω,_,L,hy,hs⟩ := finite_upper pre A B hr he he' hη
  have hw (w : Fin n → Ω) : Physical p (arrange e (L.fit pre w)) :=
    (physical_iff hi ho).mpr ((h _).mp (hy w))
  refine ⟨n*t, ⟨t,n,hp,ht,le_rfl,Ω,inferInstance,reroute e L,_,hw,?_⟩,?_⟩
  · intro Z hz
    let X := arrange e.symm Z
    have hx : pre.Deterministic X := h.pull hz.proc
    have heq : arrange e X = Z := reverse e.symm Z
    have hw' : (fun w : Fin n → Ω => Forecast p Z (arrange e (L.fit pre w)) ε) =
        fun w => pre.dist X (L.fit pre w) / 2 ≤ ε := by
      funext w
      rw [← heq,h.forecast hx (hw w),reverse,div_le_iff₀ (by norm_num : (0:ℝ) < 2),
        mul_comm ε]
    rw [hw',← heq,reroute_law]
    exact hs X hx
  · rwa [Fintype.card_congr e,Nat.cast_mul]

theorem Corresponds.lower (h : Corresponds pre e)
    (hb : 2 ≤ Fintype.card B) (hr : 0 < R)
    (he : 0 < ε) (he' : Block.Lower.scale * (2 * ε) < 1 / 2) (hη : η ≤ 1 / 2)
    (hn : N ∈ permitted pre e R ε η) :
    Block.Learn.target (Fintype.card (history p)) R ε ≤ Block.Learn.lowerConstant * N := by
  obtain ⟨n,hn,I,_,Y,hm,hy,q,hq,hs⟩ := hn
  have hY := (arrange_continuous e.symm).measurable.comp hm
  have ht := hq.strategy hb hr (by positivity : 0 < 2*ε) he' hY
  have hh : ∀ X : Source B (T × A), (1:ℝ)/2 ≤
      (hq.simulate.law X).real {y | pre.dist X.val (arrange e.symm (Y y)) ≤ 2*ε} := by
    intro X
    have heq : {y | pre.dist X.val (arrange e.symm (Y y)) ≤ 2*ε} =
        {y | Forecast p (arrange e X.val) (Y y) ε} := by
      ext y
      exact (h.forecast (pre.of_device X.property) (hy y)).symm
    rw [heq]
    exact (by linarith : (1:ℝ)/2 ≤ 1 - η).trans (hs X)
  specialize ht hh
  dsimp only at ht
  rw [Fintype.card_congr e,pre.full_card A B,Block.Learn.target,Block.Learn.lowerConstant]
  have hc := Block.Lower.scale_pos
  rw [div_le_iff₀ (by positivity)]
  exact ((div_le_iff₀ (by positivity)).mp (ht.trans (Nat.cast_le.mpr hn))).trans_eq (by ring)

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
