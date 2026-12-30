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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitStates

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

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}

variable {α β γ ι : Type} {R N M : ℕ}

variable {p j : ℕ} {u : ℝ}


theorem state_trivial (hx : proc (states n) X) (hy : proc (states n) Y)
    (hξ : 0 < ξ) (h : 1 / 64 < scale (dim (states n)) N ξ) : stateUses N ξ X Y := by
  intro L w hw hl
  have h₁ := (distance_range hx hy L).2
  refine le_min h₁ ?_
  rcases lt_or_ge w 1 with hc|hc
  · have hzero (l) (he : l ∈ L) : (l.sum:ℝ) ≤ 0 := by
      have hh : l.sum < 1 := by exact_mod_cast (hl l he).trans_lt hc
      simp [show l.sum = 0 by omega]
    have he := state_segment hx hy le_rfl hzero
    exact (show distance (states n) L X Y ≤ 0 by simpa using he).trans (margin_nonneg _ _ _ _)
  exact h₁.trans (margin_large hξ hw (by nlinarith [mul_le_mul_of_nonneg_left h.le hw]))

omit [Nonempty n] in
theorem state_constant (hx : proc (states n) X) (hy : proc (states n) Y)
    (hd : dim (states n) = 0) (N : ℕ) (ξ : ℝ) : stateUses N ξ X Y := by
  have he := constant hd hx hy
  subst Y
  intro L w _ _
  have hn := le_min zero_le_one (margin_nonneg (dim (states n)) N ξ w)
  apply Real.sSup_le _ hn
  rintro _ ⟨_,_,_,_,_,_,rfl⟩
  simpa using hn

theorem states_only (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
    (hn : 0 < N) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ P : Eval n (Model (states n)), Lab (states n) 1 N P ∧
      ∀ X, proc (states n) X → P X (miss (fun W => stateUses N ξ X W.val)) ≤ ξ := by
  by_cases hd : dim (states n) = 0
  · exact fixed _ (fun _ hx Y => state_constant hx Y.prop hd N ξ) N 1 hξ.le
  by_cases hs : scale (dim (states n)) N ξ ≤ 1/64
  · obtain ⟨P,hp,h⟩ := real_only (Testing.State.proper n) (Nat.pos_of_ne_zero hd) hn
      (by decide : 0 < 1) hξ hξ' hs
    exact ⟨P,hp,fun X hx => hp.improve hx (fun Y hy => state_bound hx Y.prop hξ hy) (h X hx)⟩
  exact fixed _ (fun _ hx Y => state_trivial hx Y.prop hξ (lt_of_not_ge hs)) N 1 hξ.le

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
