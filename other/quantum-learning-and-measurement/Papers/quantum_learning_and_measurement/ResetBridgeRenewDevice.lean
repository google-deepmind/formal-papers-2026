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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewAll

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}

/-- `constantFactor` is given by `multiplier (ξ/2) * √12`. -/
def constantFactor (ξ : ℝ) := multiplier (ξ/2) * √12

lemma margin_eq (p N : ℕ) (ξ : ℝ) (w : ℝ) :
    margin p N (ξ/2) (12 * w) = constantFactor ξ * p * √(w/N) := by
  rw [margin,constantFactor,mul_div_assoc,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 12)]
  ring

/-- `predictions` is given by `Records.AllArchives V N R ξ X Y ∧ ∀ (m : ℕ) (L : Set (List ℕ)),
Schedules m L → sSup (broadErrors V L X Y) ≤ min 1 (constantFactor ξ * dim V * √(((m:ℝ) + F m L /
R)/N))`. -/
def predictions (V : Submodule ℝ (Mat A)) (N R : ℕ) (ξ : ℝ) (X Y : Mat A) :=
  Records.AllArchives V N R ξ X Y ∧
    ∀ (m : ℕ) (L : Set (List ℕ)), Schedules m L →
      sSup (broadErrors V L X Y) ≤
        min 1 (constantFactor ξ * dim V * √(((m:ℝ) + F m L / R)/N))

omit [Nonempty A] in
theorem common_event (hx : proc V X) (hy : proc V Y)
    (h : common V N R (ξ / 2) X Y) : predictions V N R ξ X Y := by
  refine ⟨Records.all_archives hx hy h.1,fun m L hs => ?_⟩
  rw [errors_eq hs hx hy,← margin_eq]
  exact h.2 m L hs

theorem calibrated (hv : traceless V) (hn : 0 < N) (hr : 0 < R)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ P : Eval A (Model V), Lab V R N P ∧ FiniteLaw V P ∧
      ∀ X, proc V X → P X (miss (fun W => predictions V N R ξ X W.val)) ≤ ξ := by
  obtain ⟨p,hp,h⟩ := simultaneous hv hn hr (show 0 < ξ/2 by positivity) (by linarith)
  exact ⟨p,hp,hp.finite,fun X hx => (hp.improve hx (fun W hw =>
    common_event hx W.prop hw) (h X hx)).trans_eq (by ring)⟩

open QuantumLearning.CombFactor

theorem physical {p : List Port}
    (ha : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (hn : 0 < N) (hr : 0 < R) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ (q : Instrument p (Model (portSpace p))) (model : Model (portSpace p) → Circuit p),
      Procedure p R N q ∧
      (∀ W s, (model W).ValidAt s ∧ (model W).scaled s = W.val) ∧
      ∀ (c : Circuit p) (s : ℂ), c.ValidAt s →
        q c s (miss (fun W => predictions (portSpace p) N R ξ (c.scaled s) W.val)) ≤ ξ := by
  let _ := history_nonempty p ha ho
  obtain ⟨u,hu,_,h⟩ := calibrated (portSpace_traceless p) hn hr hξ hξ'
  obtain ⟨q,hq,hqp⟩ := hu.implement ha ho
  choose model hm using fun W : Model (portSpace p) => portProcess_realized ha ho W.prop
  exact ⟨q,model,hq,hm,fun c s hc => by rw [hqp c s hc]; exact h _ (c.physical s hc)⟩

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
