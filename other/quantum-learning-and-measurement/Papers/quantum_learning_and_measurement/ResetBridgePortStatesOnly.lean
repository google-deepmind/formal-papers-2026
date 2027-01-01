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

public import Papers.quantum_learning_and_measurement.ResetBridgePortLists

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Compete

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}
open Fit

variable {L : Set (List ℕ)} {l : List ℕ}
variable {R N M : ℕ} {ξ ε : ℝ} {Q : Eval n (Model V)}

theorem state_budget (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
    (hr : 0 < R) (he : 0 < ε) (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hw : 0 ≤ w) (hl : ∀ l ∈ L, (l.sum : ℝ) ≤ w) :
    enough (dim (states n)) (ξ/2) w ε + 1 ∈ budgets (states n) L R ε ξ := by
  obtain ⟨U,hu,hs⟩ := states_sufficient n (Nat.succ_pos (enough (dim (states n)) (ξ/2) w ε))
    (half_pos hξ) (by linarith) he
  obtain ⟨Q,hq,hQ⟩ := broad_success hu (hs L w hw hl (Nat.le_succ _))
  exact ⟨Q,hq.longer hr,fun X hx => (hQ X hx).trans (by linarith)⟩

theorem state_cost_zero (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (R : ℕ)
    (he : 0 ≤ ε) (hξ : 0 ≤ ξ) (hl : ∀ l ∈ L, (l.sum : ℝ) ≤ 0) :
    Sharp (states n) L R ε ξ 0 := by
  apply sharp_zero
  refine ⟨ret ⟨1,proc_one _⟩,.endAt _,fun X hx => ?_⟩
  have hh : distance (states n) L X 1 ≤ ε := by
    have ht := state_segment hx (proc_one _) le_rfl hl
    simp only [zero_mul,Real.sqrt_zero,min_eq_right zero_le_one] at ht
    exact ht.trans he
  simpa only [ret,miss,hh,↓reduceIte]

theorem states_rate (hn : 1 < Fintype.card n) (hm : ∀ l ∈ L, l.sum ≤ m)
    (hl : ∃ l ∈ L, l.sum = m) (hr : 0 < R) (he : 0 < ε) (he' : ε ≤ 1 / 32)
    (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) : Sharp (states n) L R ε ξ m := by
  have hc (l) (h : l ∈ L) : (l.sum:ℝ) ≤ m := by exact_mod_cast hm l h
  by_cases hz : m = 0
  · rw [hz,Nat.cast_zero] at hc ⊢
    exact state_cost_zero n R he.le hξ.le hc
  have hw : (1:ℝ) ≤ m := by exact_mod_cast (Nat.pos_of_ne_zero hz)
  refine sharp_of_bounds he (by linarith) hw
    (state_budget n hr he hξ (by linarith) (by positivity) hc) ?_
  rintro N ⟨Q,hq,hs⟩
  obtain ⟨A,B,hf⟩ := state_flag hn
  obtain ⟨l,hl,rfl⟩ := hl
  have ht := hs.first hq hf hl he he' hξ'.le
  linarith only [ht,show 0 ≤ (N:ℝ) * ε^2 by positivity]

theorem states_list_rate (hn : 1 < Fintype.card n) (l : List ℕ) (hr : 0 < R)
    (he : 0 < ε) (he' : ε ≤ 1 / 32) (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    Sharp (states n) {l} R ε ξ l.sum :=
  states_rate hn (by simp) ⟨l,Set.mem_singleton _,rfl⟩ hr he he' hξ hξ'

theorem states_fixed_rate (hn : 1 < Fintype.card n) (m : ℕ) (hk : 0 < k) (hr : 0 < R)
    (he : 0 < ε) (he' : ε ≤ 1 / 32) (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    Sharp (states n) (capped m k) R ε ξ m := by
  have h : (List.replicate m 1).sum = m := by simp [List.sum_replicate]
  refine states_rate hn (fun _ hl => hl.1) ⟨_,⟨h.le,?_⟩,h⟩ hr he he' hξ hξ'
  intro i hi
  rw [(List.mem_replicate.mp hi).2]
  exact ⟨by decide,hk⟩

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
