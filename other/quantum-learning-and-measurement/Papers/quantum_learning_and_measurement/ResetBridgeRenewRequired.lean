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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewCosts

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
open Reuse.Compete MeasureTheory
variable {M : ℝ → Mat A} {l : List ℕ} {r : Mat A → ℝ}

omit [Nonempty A] in
theorem flag_cost (hn : N ∈ classicalStopCosts V L R ε ξ)
    (h : Flag V X Z) (hl : Schedules m L) (he : 0 < ε) (hs : ε ≤ 1 / 32) (hξ : ξ ≤ 1 / 2) :
    (1-2*ξ)^2 * m ≤ 2048 * N * ε^2 := by
  obtain ⟨l,hh⟩ := hl.nonempty
  rw [← hl.total _ hh]
  exact Records.first_price (preset_subset hn) h hh he hs hξ

omit [Nonempty A] in
theorem phase_cost (hn : N ∈ classicalStopCosts V L R ε ξ)
    (h : Rotor V M) (hl : Schedules m L) (he : 0 < ε) (hs : ε ≤ 1 / 40) (hξ : ξ ≤ 1 / 2) :
    (1-2*ξ)^2 * F m L ≤ 1600 * N * R * ε^2 := by
  rcases Nat.eq_zero_or_pos m with hm|hm
  · subst m
    rw [F_zero,mul_zero]
    positivity
  obtain ⟨a,b,r,hab,hr,hg⟩ := separated h hl hm he hs
  obtain ⟨H,hH,ht⟩ := event_test hn (h.physical _) (h.physical _) hr hg hξ
  have hd := ht.trans (hH.phase h.toHarmonic a b)
  have hf : 0 < F m L := zero_lt_one.trans_le (F_one hl hm)
  rw [hab,div_pow,Real.sq_sqrt hf.le,← mul_div_assoc] at hd
  exact ((le_div_iff₀ hf).mp hd).trans_eq (by ring)

omit [Nonempty A] in
theorem required (hn : N ∈ classicalStopCosts V L R ε ξ)
    (h : Rotor V M) (hl : Schedules m L) (hr : 0 < R)
    (he : 0 < ε) (hs : ε ≤ 1 / 40) (hξ : ξ ≤ 1 / 2) :
    (1-2*ξ)^2 * price m R L ≤ 3648 * N * ε^2 := by
  have h₁ := flag_cost hn h.flag hl he (by linarith) hξ
  have h₂ := phase_cost hn h hl he hs hξ
  have h₃ : (1-2*ξ)^2 * (F m L / R) ≤ 1600 * N * ε^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (R:ℝ))]
    linarith only [h₂]
  rw [price,_root_.mul_add]
  linarith only [h₁,h₃]

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
