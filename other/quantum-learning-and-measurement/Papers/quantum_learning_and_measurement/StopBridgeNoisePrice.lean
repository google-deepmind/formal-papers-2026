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

public import Papers.quantum_learning_and_measurement.StopBridgeNoiseJoint

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}

namespace Noise
variable {B : Bool → Mat (Slots n D)} {C : Mat (D × D)} {E : Mat D}

/-- `Available` is given by `Fintype.card D = 2 → ∃ E : Mat D, Witness E`. -/
def Available (D : Type) [Fintype D] [DecidableEq D] :=
  Fintype.card D = 2 → ∃ E : Mat D, Witness E

omit [DecidableEq D] in
theorem multiplier (hd : Fintype.card D = 2) (he : 1 / 2 < ε) :
    (Fintype.card D:ℝ) / ε * log 9 ≤ 12 * π := by
  have hm : (Fintype.card D:ℝ) / ε ≤ 4 := by
    rw [hd,div_le_iff₀ (by linarith : 0 < ε)]
    norm_num
    linarith
  refine (mul_le_mul_of_nonneg_right hm (log_nonneg (by norm_num))).trans ?_
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9),pi_gt_three]

theorem ChannelConfidence.exact (hc : ChannelConfidence B ε η) (ht : JointTester B)
    (hw : Available D) (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hp : 0 < η) (hp' : η ≤ 1) (hn : law B 1 true = 1) :
    (Fintype.card D:ℝ) / ε * log (1/η) ≤ 12 * π * n := by
  by_cases hh : ε ≤ 1/2 ∨ 3 ≤ Fintype.card D
  · exact hc.unitary.exact ht hn ⟨hd,he,he',hh⟩ hp hp'
  push Not at hh
  have h2 : Fintype.card D = 2 := by omega
  obtain ⟨E,hE⟩ := hw h2
  refine (mul_le_mul_of_nonneg_left (hc.log_price ht hE he' hp hn) (by positivity)).trans ?_
  rw [mul_comm (n:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (multiplier h2 hh.1) (by positivity)

theorem ChannelConfidence.two (hc : ChannelConfidence B ε η) (ht : JointTester B)
    (hw : Available D) (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hp : 0 < η) (hp' : η ≤ 1 / 3) (hn : law B 1 false ≤ η) :
    (Fintype.card D:ℝ) / ε * log (1/η) ≤ 192 * π * n := by
  by_cases hh : ε ≤ 1/2 ∨ 3 ≤ Fintype.card D
  · exact hc.unitary.bilateral ht hn ⟨hd,he,he',hh⟩ hp hp'
  push Not at hh
  have h2 : Fintype.card D = 2 := by omega
  obtain ⟨E,hE⟩ := hw h2
  refine (mul_le_mul_of_nonneg_left (hc.two_price ht hE he' hp hp' hn) (by positivity)).trans ?_
  have h := mul_le_mul_of_nonneg_right (multiplier h2 hh.1) (show 0 ≤ (n:ℝ) by positivity)
  linarith only [h,show 0 ≤ π * n by positivity]

theorem ChannelConfidence.exponent (hc : ChannelConfidence B ε η) (ht : JointTester B)
    (hw : Available D) (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hp : 0 < η) (hp' : η ≤ 1) (hn : law B 1 true = 1) :
    log (1/η) ≤ 24 * π * Short.scale (Fintype.card D) n ε := by
  rw [show 24*π=2*(12*π) by ring]
  apply Short.combine hd he hp (Short.miss hc.unitary ht hn hd he he') (by linarith [pi_gt_three])
  have hh := hc.exact ht hw hd he he' hp hp' hn
  have hv : 0 < (Fintype.card D:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Short.linear]
  field_simp at hh ⊢
  linarith

theorem ChannelConfidence.miss (hc : ChannelConfidence B ε η) (ht : JointTester B)
    (hw : Available D) (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hn : law B 1 true = 1) :
    exp (-(24 * π * Short.scale (Fintype.card D) n ε)) ≤ η := by
  by_contra! h
  have hs := Short.scale_nonneg (Fintype.card D) n he
  have hp : 0 ≤ 24 * π * Short.scale (Fintype.card D) n ε := by positivity
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt h (exp_pos _))
  have hx0 : 0 < x := (le_max_right η 0).trans_lt hx
  have hx1 := hx'.le.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hp))
  have hc' : ChannelConfidence B ε x := fun C hC hD => (hc C hC hD).trans
    ((le_max_left η 0).trans hx.le)
  have hh := hc'.exponent ht hw hd he he' hx0 hx1 hn
  have hl := log_lt_log hx0 hx'
  rw [log_exp] at hl
  rw [one_div,log_inv] at hh
  linarith

end Noise
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
