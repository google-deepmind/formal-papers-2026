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

public import Papers.quantum_learning_and_measurement.LearnBridgeBillExpected

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Absorbing all inverse-variance charges into the scan and inverse square scales
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Billing
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}

open scoped Classical in
theorem mass (hp : Moment P s) (hs : 0 < s) (ℓ : ℕ) :
    ∑ a : Project.Index ℓ, (Project.height s ℓ + P.both a.val) ≤
      (2+32*M)/dyad ℓ (Bands.order s) := by
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,add_div]
  refine add_le_add ?_ (Project.trace hp hs ℓ)
  have hb := size_pos ℓ
  by_cases h : 1 < s
  · rw [Project.height,ite_eq_left h,Bands.order,min_eq_right h.le,dyad_one]
    refine (mul_le_mul_of_nonneg_right (Gate.count_le _)
      (by positivity : 0 ≤ 1/size ℓ^2)).trans_eq ?_
    field_simp
  have := dyad_pos ℓ (Bands.order s)
  rw [Project.height,ite_eq_right h,mul_zero]
  positivity

open scoped Classical in
theorem small_share (hd : Cover s δ J) (ℓ : ℕ) :
    (1/dyad ℓ (Bands.order s))/Project.quota s δ J ℓ ^2 ≤ 1/δ^2 * decay s ℓ := by
  have hδ := hd.accuracy
  have hp := order_pos hd.positive
  have ha := dyad_pos ℓ (Bands.order s)
  have hb := dyad_pos ℓ (Bands.order s/4)
  have ht : δ / dyad ℓ (Bands.order s / 4) ≤ Project.quota s δ J ℓ := le_max_left _ _
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) ht 2)).trans ?_
  have hh := dyad_exp ℓ (by push_cast; linarith :
    (↑(2:ℕ):ℝ) * (Bands.order s / 4) + Bands.order s / 4 ≤ Bands.order s)
  rw [dyad_add,← dyad_pow] at hh
  rw [decay]
  field_simp
  exact hh

open scoped Classical in
theorem bulk (B : BinaryDevice) (hd : Cover s δ J) (N ℓ : ℕ) :
    let t := Project.quota s δ J ℓ
    Fintype.card (Project.Index ℓ) * (1/t + B.ρ/t^2) ≤
      2 * Gate.interim B s δ J N ℓ := by
  have ht := Project.quota_pos s hd.accuracy J ℓ
  have hv := Gate.surplus_nn s ht ℓ
  have hz := size_pos ℓ
  have hρ := B.rho_nonneg
  have hg := (search_size ℓ).le
  have hu := startup_pos B ht hg N
  dsimp only
  refine (mul_le_mul (Gate.count_le ℓ) (startup_fog B ht hg N)
    (by positivity) (by positivity)).trans ?_
  rw [Gate.interim,mul_assoc,mul_comm (size ℓ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity)) hu.le) zero_le_two


end Billing
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
