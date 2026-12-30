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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteLiteral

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

/-- `Trimming.design` has type `Set ℕ` in the companion construction. -/
def Trimming.design (h : Trimming p q) (R : ℕ) (ε η : ℝ) : Set ℕ :=
  {N | ∃ t n : ℕ, 0 < t ∧ t ≤ R ∧ n*t ≤ N ∧
    ∃ (Ω : Type) (_ : Fintype Ω) (L : Readout (history q) t Ω)
      (Y : (Fin n → Ω) → Sq p ℂ), (∀ w, Physical p (Y w)) ∧
      ∀ Z, Physical p Z → 1 - η ≤ Block.Learn.chance (results L (h.restrict Z))
        (fun w => Forecast p Z (Y w) ε)}

lemma Trimming.push_iff (h : Trimming p q) {X : Sq q ℂ} (hx : Physical q X)
    (hz : Physical p Z) :
    Forecast p (h.extend X) Z ε ↔ Forecast q X (h.restrict Z) ε := by
  have he := h.forecast (ε := ε) hx (h.restrict_valid _ hz)
  rwa [h.right _ hz] at he

lemma Trimming.pull_iff (h : Trimming p q) {X : Sq q ℂ} (hx : Physical q X)
    (hz : Physical p Z) :
    Forecast p Z (h.extend X) ε ↔ Forecast q (h.restrict Z) X ε := by
  have he := h.forecast (ε := ε) (h.restrict_valid _ hz) hx
  rwa [h.right _ hz] at he

theorem Trimming.design_eq (h : Trimming p q) :
    h.design R ε η = fixed q R ε η := by
  ext N
  constructor
  · rintro ⟨t,n,hp,ht,hn,Ω,_,L,Y,hy,hs⟩
    refine ⟨t,n,hp,ht,hn,Ω,inferInstance,L,h.restrict ∘ Y,
      fun w => h.restrict_valid _ (hy w),?_⟩
    intro X hx
    specialize hs _ (h.extend_valid X hx)
    simpa only [h.left, h.push_iff hx (hy _),Function.comp_apply] using hs
  · rintro ⟨t,n,hp,ht,hn,Ω,_,L,Y,hy,hs⟩
    refine ⟨t,n,hp,ht,hn,Ω,inferInstance,L,h.extend ∘ Y,
      fun w => h.extend_valid _ (hy w),?_⟩
    intro X hx
    simpa only [Function.comp_apply,h.pull_iff (hy _) hx] using
      hs _ (h.restrict_valid X hx)

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
