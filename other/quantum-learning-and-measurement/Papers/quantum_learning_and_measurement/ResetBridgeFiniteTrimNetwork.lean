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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteTrimDesign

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

/-- `Trimming.network` has type `Set ℕ` in the companion construction. -/
def Trimming.network (h : Trimming p q) (pre : Earlier T)
    (e : history q ≃ B × T × A) (R : ℕ) (ε η : ℝ) : Set ℕ :=
  {N | ∃ n, n ≤ N ∧ ∃ (I : Type) (_ : MeasurableSpace I) (Y : I → Sq p ℂ),
      Measurable Y ∧ (∀ y, Physical p (Y y)) ∧
      ∃ (u : Source B (T × A) → Set I → ℝ) (hu : Interactive (pre.start A) R n u),
        ∀ X : Source B (T × A), 1 - η ≤
          (hu.simulate.law X).real {y | Forecast p (h.extend (arrange e X.val)) (Y y) ε}}

omit [Nonempty B] in
theorem Trimming.network_eq (h : Trimming p q) {e : history q ≃ B × T × A}
    (he : Corresponds pre e) :
    h.network pre e R ε η = permitted pre e R ε η := by
  have hx (X : Source B (T × A)) : Physical q (arrange e X.val) :=
    (physical_iff h.coreIn h.coreOut).mpr ((he _).mp (pre.of_device X.property))
  ext N
  constructor
  · rintro ⟨n,hn,I,_,Y,hm,hy,u,hu,hs⟩
    refine ⟨n,hn,I,inferInstance,h.restrict ∘ Y,h.restrict_cont.measurable.comp hm,
      fun y => h.restrict_valid _ (hy y),u,hu,?_⟩
    intro X
    simpa only [h.push_iff (hx X) (hy _), Function.comp_apply] using hs X
  · rintro ⟨n,hn,I,_,Y,hm,hy,u,hu,hs⟩
    refine ⟨n,hn,I,inferInstance,h.extend ∘ Y,h.extend_cont.measurable.comp hm,
      fun y => h.extend_valid _ (hy y),u,hu,?_⟩
    intro X
    simpa only [h.forecast (hx X) (hy _), Function.comp_apply] using hs X

theorem Trimming.minimax (h : Trimming p q) {e : history q ≃ B × T × A}
    (he : Corresponds pre e)
    (hb : 2 ≤ Fintype.card B) (hr : 0 < R)
    (hε : 0 < ε) (hε' : Block.Lower.scale * (2 * ε) < 1 / 2)
    (hη : 0 < η) (hη' : η ≤ 1 / 2)
    {S : Set ℕ} (hu : h.design R ε η ⊆ S) (hl : S ⊆ h.network pre e R ε η) :
    Achieved S q R ε η := by
  rw [h.design_eq] at hu
  rw [h.network_eq he] at hl
  exact he.minimax h.coreIn h.coreOut hb hr hε hε' hη hη' hu hl

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
