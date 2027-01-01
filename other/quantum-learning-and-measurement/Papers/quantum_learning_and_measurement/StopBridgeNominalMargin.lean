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

public import Papers.quantum_learning_and_measurement.StopBridgeOpen

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}
variable {P : Matrix b a ℂ} {W : ι → Matrix b a ℂ} {G : Mat ι}
variable [Nonempty a] {budget : ℕ} {K : Paths n a b ω m} {Z : ι → Mat n}

omit [DecidableEq ω] [DecidableEq b]

theorem nominal_distance (hk : Runs n b budget K) (hm : 2 ≤ m)
    (hi : Pᴴ * P = 1) :
    evaluation P P (output (K (fun _ => 1))) * (residual P budget / Fintype.card a) ≤
      1 - evaluation P P (output (K (fun _ => 1))) := by
  have hp : ‖normalize P‖^2 = 1 := by
    rw [normalize_norm,hs,hi,trace_one,Complex.natCast_re]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let B := K (fun _ => 1)
  have hr (x : ω) : (B x).rank ≤ budget := by
    let j : Fin m := ⟨0,by omega⟩
    obtain ⟨d,_,hd,C,L,_,he,_⟩ := hk.cut (fun _ : Unit => 1) j hm x
    change (K (fun _ => 1) x).rank ≤ _
    rw [← he]
    exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_le_card_height _).trans hd)
  rw [eval_nominal,← Score.mass_complement hp (show ∑ h, ‖(normalize ∘ B) h‖ ^ 2 = 1 from
    normalized_paths hk),Score.mass,Finset.sum_mul]
  apply sum_le_sum
  intro h _
  let c := ⟪normalize P,normalize (B h)⟫_ℂ
  change ‖c‖^2 * _ ≤ ‖normalize (B h) - c • normalize P‖^2
  rw [← normalize_linear,normalize_norm,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (best_rank _ _ (hr h)) (Nat.cast_nonneg _)

theorem nominal_threshold (hk : Runs n b budget K) (hm : 2 ≤ m)
    (hi : Pᴴ * P = 1)
    (hr : 1 - evaluation P P (output (K (fun _ => 1))) < 1 / (4 * Fintype.card a : ℝ)) :
    Fintype.card a ≤ budget := by
  by_contra! h
  have hx : (1:ℝ) ≤ ((Fintype.card a - budget : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt h
  have hp : (Pᴴ * P - (1/2 : ℂ) • 1).PosSemidef := by rw [hi]; exact one_window.lower
  have he := (div_le_div_of_nonneg_right hx (by norm_num : (0:ℝ) ≤ 2)).trans
    (residual_lower hp budget)
  have hd : 1 / (4 * Fintype.card a : ℝ) ≤ 1/2 := by
    have ha : 1 ≤ (Fintype.card a : ℝ) := by exact_mod_cast Fintype.card_pos
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ht : 1/2 ≤ evaluation P P (output (K (fun _ => 1))) := by linarith
  have hl := mul_le_mul ht (div_le_div_of_nonneg_right he (Nat.cast_nonneg (Fintype.card a)))
    (by positivity) (by linarith)
  have hb := hl.trans (nominal_distance hk hm hi)
  exact hr.not_ge (le_trans (le_of_eq (by ring)) hb)

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
