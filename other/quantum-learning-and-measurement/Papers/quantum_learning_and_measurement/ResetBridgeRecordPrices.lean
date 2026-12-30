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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordRisk

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}
open Precision Fit

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Z : Mat n}
variable {L : Set (List ℕ)} {l : List ℕ} {Q : Ω → Mat n → ℝ}
variable {N R m k : ℕ} {ε ξ w : ℝ}
open Compete

variable {G : Batch n k → Y → ℝ} {c : Y → ℕ} {H : Mat n → ℝ}
open scoped ENNReal

variable {T : Type} [MeasurableSpace T] {p : Mat n → Measure T} {d : T → Model V}

omit [Nonempty n] in
theorem first_price (hn : N ∈ classicalCosts V L R ε ξ)
    (h : Flag V X Z) (hl : l ∈ L) (he : 0 < ε) (he' : ε ≤ 1 / 32) (hξ : ξ ≤ 1 / 2) :
    (1-2*ξ)^2 * l.sum ≤ 2048 * N * ε^2 := by
  by_cases hm : 0 < l.sum
  · have hm' : (1:ℝ) ≤ l.sum := by exact_mod_cast hm
    have hu : 8*ε ∈ Set.Icc (0:ℝ) (1/4) := ⟨by linarith,by linarith⟩
    have ha := rate_zero hm'
    have hb := rate_mem hm' hu
    obtain ⟨H,hH,ht⟩ := classical_test hn (h.low.blend h.high ha.1.le ha.2.le)
      (h.low.blend h.high hb.1.le hb.2.le) (h.separate hl hm hu (by linarith)) hξ
    exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg l.sum)).trans
      ((hH.rate_bound h.low h.high hm' hu).trans_eq (by ring))
  rw [Nat.eq_zero_of_not_pos hm,Nat.cast_zero,mul_zero]
  positivity

omit [Nonempty n] in
theorem second_price (hn : N ∈ classicalCosts V L R ε ξ) {F : ℝ → Mat n}
    (h : Rotor V F) (hl : l ∈ L) (he : 0 < ε) (he' : ε ≤ 1 / 512) (hξ : ξ ≤ 1 / 2) :
    (1-2*ξ)^2 * squares l ≤ 1024 * N * R * ε^2 := by
  rcases (squares_nonneg l).eq_or_lt with hz | hz
  · rw [← hz,mul_zero]
    positivity
  obtain ⟨ht,hg⟩ := small_angle hz he he'
  obtain ⟨H,hH,hu⟩ := classical_test hn (h.physical _) (h.physical _) (h.separate hl ht hg) hξ
  have h1 := hu.trans (hH.phase h.toHarmonic 0 _)
  rw [sub_zero,div_pow,Real.sq_sqrt hz.le,← mul_div_assoc] at h1
  exact ((le_div_iff₀ hz).mp h1).trans_eq (by ring)

omit [Nonempty n] in
theorem required (hn : N ∈ classicalCosts V L R ε ξ) {F : ℝ → Mat n}
    (h : Rotor V F) (hl : l ∈ L)
    (hr : 0 < R) (he : 0 < ε) (he' : ε ≤ 1 / 512) (hξ : ξ ≤ 1 / 2) :
    (1-2*ξ)^2 * weight R l ≤ 4096 * N * ε^2 := by
  have h1 := first_price hn h.flag hl he (by linarith) hξ
  have h2 := second_price hn h hl he he' hξ
  have hb : (1-2*ξ)^2 * (squares l / R) ≤ 2048 * N * ε^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (R:ℝ))]
    linarith only [h2,show 0 ≤ (N:ℝ) * R * ε^2 by positivity]
  refine (mul_le_mul_of_nonneg_left (two_costs R l).2 (sq_nonneg _)).trans ?_
  change (1-2*ξ)^2 * (2 * max (l.sum:ℝ) (squares l / R)) ≤ _
  rcases le_total (l.sum:ℝ) (squares l / R) with hm | hm
  · rw [max_eq_right hm]
    linarith only [hb]
  · rw [max_eq_left hm]
    linarith only [h1]

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
