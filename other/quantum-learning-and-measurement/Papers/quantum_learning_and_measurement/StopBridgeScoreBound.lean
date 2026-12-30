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

public import Papers.quantum_learning_and_measurement.StopBridgeCrossTerm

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
namespace Score

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : E} {W : ι → E} {B : ω → E} {Y : ι → ω → E} {G : Mat ι}

/-- `cap` is given by `(m : ℝ)*t - 1/2*((m : ℝ) - 1)*r*τ + m * Real.sqrt (2 * (1-r) * t)`. -/
def cap (m t : ℕ) (r τ : ℝ) :=
  (m : ℝ)*t - 1/2*((m : ℝ) - 1)*r*τ + m * Real.sqrt (2 * (1-r) * t)

omit [DecidableEq ω] [DecidableEq ι]

theorem Reference.accumulate [Nonempty ι] (hs : Reference P W) (hm : 0 < m)
    (hb : ∑ h, ‖B h‖ ^ 2 = 1) {Y : Fin m → ι → ω → E}
    (hy : ∀ j, ∑ i, ∑ h, ‖Y j i h‖ ^ 2 = (Fintype.card ι : ℝ)) {τ : ℝ}
    (hl : ∀ j : Fin m, j.val+1 < m → mass P B * τ ≤ 1 - mass P B + loss P W B (Y j)) :
    ∑ j, (first P W B (Y j) + second P W B (Y j)) ≤ cap m (Fintype.card ι) (mass P B) τ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Finset.sum_add_distrib,Fin.sum_univ_castSucc]
  have hu := sum_le_sum (s:=univ) (fun (j : Fin k) _ =>
    hs.first_deficit hb (hy j.castSucc) (hl j.castSucc (by simp)))
  have hv := sum_le_sum (s:=univ) (fun j _ => hs.second_bound hb (hy j))
  refine le_trans (add_le_add (add_le_add hu (hs.first_bound hb (hy (Fin.last k)))) hv) ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,cap,Nat.cast_succ]
  exact le_of_eq (by ring)

theorem strict_margin {m t a : ℕ} (hm : 2 ≤ m) (ht : 0 < t) (ha : 0 < a)
    {r τ : ℝ} (hr : 1 - r ≤ 1 / (2048 * (a : ℝ) ^ 2 * t))
    (hd : 1 / (2 * (a : ℝ)) ≤ τ) :
    cap m t r τ ≤ (m : ℝ) * t - m / (32 * (a : ℝ)) := by
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hc : (1/2 : ℝ) ≤ r := by
    have he : 1 ≤ (a : ℝ)^2 * t :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha') ht'
    have hx : 1 / (2048 * (a : ℝ)^2 * t) ≤ (1/2 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [he]
    linarith
  have hs : Real.sqrt (2 * (1-r) * t) ≤ 1 / (32 * (a : ℝ)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
      (show (0:ℝ) ≤ 2 by norm_num)) (Nat.cast_nonneg t)) ?_
    exact le_of_eq (by field_simp; ring)
  have hr0 : 0 ≤ r := by linarith
  have hm0 : 0 ≤ (m : ℝ)-1 := by linarith
  have hf : (m : ℝ) / (16 * (a : ℝ)) ≤ 1/2*((m : ℝ)-1)*r*τ := by
    calc
      _ = (1/2 : ℝ) * ((m : ℝ)/2) * (1/2) * (1/(2*(a : ℝ))) := by ring
      _ ≤ _ := by gcongr; linarith
  unfold cap
  have he : (m : ℝ) / (16*a) = 2*((m : ℝ)/(32*a)) := by ring
  have hl := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m)
  rw [← mul_div_assoc,mul_one] at hl
  linarith only [hf,he,hl]

end Score
end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
