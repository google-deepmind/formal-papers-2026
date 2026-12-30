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

public import Papers.quantum_learning_and_measurement.LearnBridgeRounding
public import Papers.quantum_learning_and_measurement.LearnBridgeTransfer

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The matching finite-port upper bound

Every trial supplies the normalized Choi state. The laboratory applies
a fixed finite POVM to each group of t states and retains the classical
outcome. Its classical report is a deterministic process. One success
event covers all future testers, including a test chosen after seeing
the report.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open Last Lower
open scoped Kronecker

universe u

variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {pre : Earlier T} {X Y H : Mat (B × T × A)}

variable {Ω : Type} [Fintype Ω] {t n : ℕ} {ε η : ℝ}

/-- `Readout.fit` is given by `nearest pre (rescale (L.estimate w))`. -/
def Readout.fit (L : Readout (B × T × A) t Ω) (pre : Earlier T) (w : Fin n → Ω) :=
  nearest pre (rescale (L.estimate w))

/-- `Readout.law` is given by `iid (L.prob (normalized X)) w`. -/
def Readout.law (L : Readout (B × T × A) t Ω) (X : Mat (B × T × A)) (w : Fin n → Ω) :=
  iid (L.prob (normalized X)) w

theorem Readout.law_prob (L : Readout (B × T × A) t Ω) (n : ℕ) (hx : pre.Deterministic X) :
    (∀ w : Fin n → Ω, 0 ≤ L.law X w) ∧ ∑ w : Fin n → Ω, L.law X w = 1 :=
  ⟨iid_nonneg (L.prob_nonneg hx.state), iid_sum n (L.prob_total hx.state)⟩

theorem Readout.success (L : Readout (B × T × A) t Ω) (hx : pre.Deterministic X)
    (h : chance (iid (L.prob (normalized X)))
      (fun w : Fin n → Ω => ¬ Accurate (normalized X) (L.estimate w) (ε/16)) ≤ η) :
    1 - η ≤ chance (L.law X)
      (fun w : Fin n → Ω => pre.dist X (L.fit pre w) / 2 ≤ ε) := by
  obtain ⟨hp, hs⟩ := L.law_prob n hx
  let U := fun w : Fin n → Ω => Accurate (normalized X) (L.estimate w) (ε/16)
  have he := chance_compl hs U
  change chance (L.law X) (fun w => ¬ U w) ≤ η at h
  refine le_trans ?_ (chance_mono hp (U := U) (fun _ h' => all_tests hx h'))
  linarith only [he, h]

theorem finite_upper (pre : Earlier T) (A B : Type u)
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
    {R : ℕ} (hr : 0 < R) (hε : 0 < ε) (hε' : ε ≤ 1) (hη : 0 < η) :
    ∃ t n : ℕ, 0 < t ∧ t ≤ R ∧ 0 < n ∧
    (n:ℝ) * t ≤ constant η * target (Fintype.card (B × T × A)) R ε ∧
    ∃ (Ω : Type) (_ : Fintype Ω) (L : Readout (B × T × A) t Ω),
      (∀ w : Fin n → Ω, pre.Deterministic (L.fit pre w)) ∧
      ∀ X, pre.Deterministic X →
      1 - η ≤ chance (L.law X)
        (fun w : Fin n → Ω => pre.dist X (L.fit pre w) / 2 ≤ ε) := by
  let d := Fintype.card (B × T × A)
  have hd : 0 < d := Fintype.card_pos
  have ht := length_pos hd hr
  have hn := count_pos hd hr hε hη
  refine ⟨length d R, count d R ε η, ht, min_le_left _ _, hn, count_bound hd hr hε hε' hη, ?_⟩
  obtain ⟨Ω, hΩ, L, he⟩ := accurate_readout (B × T × A) ht (min_le_right _ _)
    (show 0 < ε/16 by positivity) (by linarith)
  refine ⟨Ω, hΩ, L, fun _ => nearest_physical _ _, ?_⟩
  intro X hx
  refine L.success hx ?_
  have hc : 0 ≤ confidence η := by unfold confidence; positivity
  exact (he _ hn _ hc (length_budget d R ε η) _ hx.state).trans (confidence_tail hη)


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
